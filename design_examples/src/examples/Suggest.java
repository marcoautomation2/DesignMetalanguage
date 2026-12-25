package examples;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.FutureTask;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import examples.Law.Atom;
import examples.Law.Term;
import examples.Rules.Rule;
import forms.CheckForms;
import forms.Desugared;
import forms.Language;
import model.Design;
import model.Section.Story;
import model.Source;
import model.Token;
import parser.Lexer;
import parser.Parser;
import printer.Printer;

///Suggests new Stories about the Signatures of a design: the laws that hold in all the examples, and the ones that almost hold.
public final class Suggest{
  static void main(String[] args){ main.Folder.run(args, Suggest::of); }
  public static String of(Design d){
    var res= new FutureTask<String>(() -> new Suggest(d).all());
    new Thread(null, res, "suggest", 1L << 29).start();
    try{ return res.get(); }
    catch (ExecutionException e){ if (e.getCause() instanceof RuntimeException r){ throw r; } throw new Error(e); }
    catch (InterruptedException e){ throw new Error(e); }
  }
  private static final boolean isLong= Boolean.getBoolean("all");
  private static final int laws= 10;
  private static final int almost= 5;
  ///Below this score most of the laws are boring.
  private static final double least= 4;
  ///With fewer different examples nothing is said.
  private static final int enough= 12;
  private static final Map<String,Integer> weights= Map.ofEntries(Map.entry("round trip", 10), Map.entry("homomorphism", 9), Map.entry("commutes", 8), Map.entry("sequential", 9), Map.entry("related", 9), Map.entry("algebra", 6), Map.entry("keeps", 8), Map.entry("associative", 7), Map.entry("any order", 7), Map.entry("last wins", 6), Map.entry("symmetric", 6), Map.entry("transitive", 7), Map.entry("antisymmetric", 6), Map.entry("deterministic", 7), Map.entry("injective", 2), Map.entry("amount", 8), Map.entry("unique", 7), Map.entry("unchanged", 9), Map.entry("distributive", 5), Map.entry("absorption", 4), Map.entry("idempotent", 6), Map.entry("involution", 6), Map.entry("reflects", 5), Map.entry("result", 6), Map.entry("monotone", 6), Map.entry("measure", 4), Map.entry("order", 6), Map.entry("implies", 4), Map.entry("total", 6), Map.entry("neutral", 4), Map.entry("absorbing", 3), Map.entry("constant", 1), Map.entry("reflexive", 5), Map.entry("irreflexive", 3), Map.entry("asymmetric", 2), Map.entry("total order", 6));
  private static final Set<String> notGuarded= Set.of("implies", "constant", "irreflexive", "asymmetric", "neutral", "absorbing", "measure", "reflects", "order");
  private final Design d;
  private final Design plain;
  private final Compiler design;
  private final Printer printer;
  private final Laws source;
  private final Rules rules;
  private final long start= System.currentTimeMillis();
  private Engine engine;
  private Sampler sampler;
  private final Map<String,Trial> trials= new LinkedHashMap<>();
  private Suggest(Design d){
    this.d = d;
    printer = new Printer(new Lexer(d.table()));
    plain = Desugared.of(d).design();
    design = new Compiler(plain);
    source = new Laws(d);
    rules = new Rules(Language.of(d)::canBe);
    totals = rules.totals();
    plain.files().stream().flatMap(f -> f.sections().stream()).flatMap(s -> s instanceof model.Section.Notation n ? n.premises().stream().map(p -> p.tokens()) : s instanceof Story t ? t.steps().stream().map(p -> p.tokens()) : Stream.of()).forEach(ts -> characters(ts).forEach(c -> uses.merge(c, ts.getFirst().is("not") ? 0 : 1, Integer::sum)));
  }
  private void log(String text){ System.err.println((System.currentTimeMillis() - start) / 1000+"s "+text); }
  private void restart(int seed){
    var random= new Random(seed);
    engine = new Engine(design, random, false);
    sampler = new Sampler(engine, random);
  }
  ///Many laws have the same lines.
  private final Map<String,Premise> premises= new HashMap<>();
  private Premise premise(List<Token> ts){ return premises.computeIfAbsent(String.join(" ", ts.stream().map(Token::text).toList()), _ -> design.steps(List.of(Law.step(ts))).getFirst()); }
  private Trial trial(Law l){ return trials.computeIfAbsent(text(l), _ -> new Trial(l, this::premise)); }
  private String text(Law l){ return Stream.concat(l.lines().stream().map(printer::text), Stream.of(l.require() instanceof Atom.Exists ? "exists" : "")).collect(Collectors.joining("; ")); }
  private void search(List<Trial> all, int rounds, long steps, int most){
    for (int r= 1; r <= rounds; r += 1){
      sampler.grow(1 + (r - 1) * 5 / rounds);
      var round= r;
      all.stream().filter(t -> !(round > 2 && (t.broken.size() >= most || t.good.isEmpty() && t.broken.isEmpty()))).forEach(t -> t.run(engine, sampler, steps * round, most));
    }
  }
  private void share(List<Trial> all){
    var ops= all.stream().collect(Collectors.toMap(t -> t, t -> t.law.ops(), (a, _) -> a));
    all.stream().filter(t -> t.broken.isEmpty() && !t.good.isEmpty()).forEach(t -> t.run(engine, all.stream().filter(o -> o != t && !Collections.disjoint(ops.get(o), ops.get(t))).flatMap(o -> (o.broken.isEmpty() ? o.good : o.broken).stream().limit(5))));
  }
  private boolean isGood(Trial t){ return t.broken.isEmpty() && (t.unknown.isEmpty() || !(t.law.require() instanceof Atom.Exists)) && t.unknown.size() * 2 <= t.good.size() && hasExamples(t); }
  private boolean hasExamples(Trial t){ return t.rich(t.good) >= enough && t.isVaried() || t.good.size() >= 3 && isFinite(t.law); }
  ///The metavariables have few texts, so few examples are all the examples.
  private boolean isFinite(Law l){ return !l.vars().isEmpty() && l.vars().stream().allMatch(v -> v.sort().open().isEmpty() && engine.values.all(v.sort().nonTerminal()).isPresent()); }
  private String all(){
    if (Boolean.getBoolean("general")){ return String.join("\n\n", new General(d).all()); }
    restart(0);
    var all= source.all().stream().map(this::trial).filter(Trial::isRead).toList();
    log(all.size()+" laws");
    search(all, 3, 4000, 12);
    var few= all.stream().filter(t -> !t.good.isEmpty() && (t.broken.isEmpty() ? !hasExamples(t) : t.good.size() < 5 && canRepair(t.law))).toList();
    log("searched, "+few.size()+" laws have few examples");
    sampler.grow(5);
    few.forEach(t -> t.run(engine, sampler, weights.get(t.law.family()) >= 7 ? 100_000 : 30_000, 15));
    share(all);
    log("searched more");
    var guarded= guard(all);
    log(guarded.size()+" laws with a condition");
    var good= new ArrayList<>(Stream.concat(all.stream(), guarded.stream()).filter(this::isGood).toList());
    var smaller= smaller(good);
    good.stream().map(t -> t.law).filter(l -> l.require() instanceof Atom.Exists && l.facts().isEmpty()).flatMap(l -> l.ops().stream()).filter(Op::isFunction).forEach(totals::add);
    if (isLong){ all.stream().filter(t -> !Set.of("implies", "constant", "result", "algebra").contains(t.law.family())).forEach(t -> log("trial "+t.good.size()+" good "+t.broken.size()+" broken "+t.unknown.size()+" unknown: "+t.law.family()+": "+text(t.law))); }
    log(good.size()+" laws hold, "+smaller.size()+" with fewer facts");
    var notations= Stream.concat(Rules.of(plain, false).stream().flatMap(r -> Stream.concat(Stream.of(r), r.back())), rules.inverted(Rules.of(plain, false), source.ops)).toList();
    var said= Rules.of(plain, true).stream().flatMap(r -> Stream.concat(Stream.of(r), r.back())).toList();
    var first= chosen(smaller, notations, said, 40);
    log(first.size()+" laws are different");
    for (int seed= 1; seed <= 2; seed += 1){ restart(seed); search(first, 5, 10000, 100); }
    share(Stream.concat(first.stream(), all.stream().filter(t -> !t.broken.isEmpty())).distinct().toList());
    log("searched again: "+first.stream().filter(t -> !t.broken.isEmpty()).count()+" broken");
    var last= chosen(first.stream().filter(this::isGood).toList(), notations, said, isLong ? 60 : laws).stream().filter(t -> score(t) >= least).toList();
    var res= new ArrayList<String>();
    res.add("Laws that hold in all the examples, and that no Story says:");
    var always= first.stream().filter(this::isGood).filter(t -> t.law.require() instanceof Atom.Exists && t.law.facts().isEmpty()).toList();
    last.stream().filter(t -> !always.contains(t)).forEach(t -> res.add(shown(t)));
    if (!always.isEmpty()){ res.add(new Written(d, printer, totals).total(always.stream().map(t -> t.law).toList())+"\n  "+always.stream().mapToInt(t -> t.good.size()).min().getAsInt()+" examples for each line"); }
    var near= Stream.concat(all.stream(), first.stream()).distinct().filter(t -> isNear(t) && !guardOf.containsValue(t)).sorted(Comparator.comparing(t -> -score(t))).toList();
    res.add("Laws that almost hold:");
    choose(near, List.of(), isLong ? 40 : almost).forEach(t -> res.add(shown(t)));
    res.add("More general Stories:");
    res.addAll(new General(d).all());
    if (isLong){
      res.add("Known laws:");
      stories(good, notations, res);
    }
    log("end");
    return String.join("\n\n", res);
  }
  private void stories(List<Trial> good, List<Rule> notations, List<String> res){
    var found= Stream.concat(notations.stream(), good.stream().flatMap(t -> { var r= Rule.of(t.law); return Stream.concat(Stream.of(r), r.back()); })).toList();
    var sections= plain.files().stream().flatMap(f -> f.sections().stream()).toList();
    sections.forEach(s -> { if (s instanceof Story t && t.block().kind() == model.Kind.Story){
      var rs= Rules.story(sections, t);
      if (rs.isEmpty()){ return; }
      var n= rs.stream().filter(r -> rules.follows(r, found)).count();
      var byItself= rs.stream().filter(r -> rules.follows(r, notations)).count();
      res.add((n == rs.size() ? "FOUND" : "MISSING")+" "+n+"/"+rs.size()+" (from the Notations "+byItself+")\n"+printer.section(t));
    } });
  }
  private static List<String> characters(List<Token> ts){ return ts.stream().filter(t -> t instanceof Token.Char && !t.text().matches("[\\[\\](){},]")).map(Token::text).toList(); }
  ///How many times a character is in a condition that is not a negation: a relation that is always negated is about mistakes.
  private final Map<String,Integer> uses= new HashMap<>();
  private boolean isMistake(Op o){ return !o.isFunction() && characters(o.text()).stream().filter(c -> !c.equals("holds")).anyMatch(c -> uses.getOrDefault(c, 1) == 0); }
  private double score(Trial t){
    var l= t.law;
    var isNegative= l.require() instanceof Atom.Not;
    var names= l.ops().stream().map(Op::name).distinct().count();
    ///A counter used as an element, as in "size(H) under H".
    var isMixed= l.facts().stream().anyMatch(a -> a instanceof Atom.Fact f && f.op().isFunction() && f.op().out().isNumber() && l.atoms().anyMatch(b -> b instanceof Atom.Fact g && !g.op().section().block().head().code().predefined() && g.terms().subList(0, g.op().inputs().size()).contains(f.terms().getLast())));
    ///A condition with an operation of the law and other arguments often holds only in the examples.
    var isForced= guards.containsKey(l) && l.facts().stream().skip(l.facts().size() - guards.get(l)).anyMatch(a -> a instanceof Atom.Not n && l.atoms().filter(b -> b != a).anyMatch(b -> b.used().equals(Optional.of(n.fact().op()))));
    return (t.rich(t.good) < enough ? -2 : 0) + (isMixed ? -3 : 0) - (isForced ? 2 : 0) + weights.get(l.family()) + Math.min(3, names) - (isNegative ? l.family().equals("result") ? 4 : 2.5 : 0) - (!isNegative && l.ops().stream().anyMatch(this::isMistake) ? 2.5 : 0) - 0.4 * l.facts().stream().filter(a -> !(a instanceof Atom.Fact f && f.op().isFunction())).count() - l.facts().stream().filter(a -> a instanceof Atom.Not).count() - Math.max(0, l.facts().size() - 3) - guards.getOrDefault(l, 0) * (l.family().equals("keeps") || l.family().equals("total") || l.family().equals("round trip") || l.family().equals("unchanged") ? 0.4 : 1.2);
  }
  private List<Trial> chosen(List<Trial> good, List<Rule> notations, List<Rule> said, int most){
    var known= Stream.concat(notations.stream(), said.stream()).toList();
    return choose(good.stream().filter(t -> { var isKnown= rules.follows(Rule.of(t.law), known); if (isKnown && isLong){ log("known: "+text(t.law)); } return !isKnown; }).toList(), known, most);
  }
  ///From the best one: a law that follows from the chosen ones is not interesting, and a law about new operations is better.
  private List<Trial> choose(List<Trial> good, List<Rule> known, int most){
    var rest= new ArrayList<>(good);
    var res= new ArrayList<Trial>();
    var all= new ArrayList<>(known);
    var basic= good.stream().filter(t -> t.broken.isEmpty() && basics.contains(t.law.family()) && !guards.containsKey(t.law)).toList();
    while (res.size() < most && !rest.isEmpty()){
      var next= rest.stream().max(Comparator.comparing(t -> score(t) - again(t, res))).get();
      rest.remove(next);
      var before= Stream.concat(all.stream(), basic.stream().filter(t -> t != next && !basics.contains(next.law.family())).map(t -> Rule.of(t.law))).toList();
      var isLess= next.law.family().equals("measure") && text(next.law).contains("≤") && res.stream().anyMatch(t -> isExact(t.law) && next.law.ops().containsAll(t.law.ops()));
      if (isLess || rules.follows(Rule.of(next.law), before)){ if (isLong){ log("follows: "+text(next.law)); } continue; }
      res.add(next);
      all.add(Rule.of(next.law));
      Rule.of(next.law).back().forEach(all::add);
    }
    return List.copyOf(res);
  }
  ///It says what the number is, and not only that it is bigger or smaller.
  private static boolean isExact(Law l){ return l.require() instanceof Atom.Same || l.require() instanceof Atom.Fact f && f.op().isFunction() && f.op().out().isNumber(); }
  ///The other laws can use these ones, also when they are not chosen.
  private static final Set<String> basics= Set.of("symmetric", "transitive", "reflexive", "deterministic");
  private static double again(Trial t, List<Trial> res){
    var same= res.stream().filter(o -> o.law.ops().equals(t.law.ops())).count();
    var family= res.stream().filter(o -> o.law.family().equals(t.law.family())).count();
    var ops= t.law.ops().stream().mapToLong(p -> res.stream().filter(o -> o.law.ops().contains(p)).count()).min().orElse(0);
    return 1.5 * same + 0.5 * family + 0.7 * ops;
  }
  private boolean isNear(Trial t){
    var good= t.rich(t.good);
    var broken= t.rich(t.broken) + (t.rich(t.broken) == 0 ? t.broken.size() : 0);
    return !t.broken.isEmpty() && good >= enough && broken * 4 <= good && !Set.of("implies", "constant", "measure", "reflects", "injective", "unique").contains(t.law.family()) && !(t.law.require() instanceof Atom.Not) && !guards.containsKey(t.law);
  }
  ///The functions that always have a result.
  private final Set<Op> totals;
  private final Map<Law,Integer> guards= new HashMap<>();
  private final Map<Law,Trial> guardOf= new HashMap<>();
  private static boolean canRepair(Law l){ return !(l.require() instanceof Atom.Not) && (!notGuarded.contains(l.family()) || l.family().equals("measure") && l.require() instanceof Atom.Fact f && f.op().isFunction()); }
  ///Looks for one or two facts that are false in every broken example.
  private List<Trial> guard(List<Trial> all){
    var res= new ArrayList<Trial>();
    var todo= all.stream().filter(t -> canRepair(t.law) && !t.broken.isEmpty() && t.good.size() >= 5).toList();
    log(todo.size()+" laws to repair");
    for (int i= 0; i < 3 && !todo.isEmpty(); i += 1){
      var round= todo.stream().collect(Collectors.toMap(t -> t, this::repaired, (a, _) -> a, LinkedHashMap::new));
      log("repaired "+round.values().stream().mapToInt(List::size).sum());
      search(round.values().stream().flatMap(List::stream).distinct().toList(), 3, 8000, 15);
      round.forEach((t, rs) -> rs.forEach(r -> { r.broken.forEach(e -> t.broken.add(e)); if (r.broken.isEmpty()){ res.add(r); guardOf.put(r.law, t); } }));
      todo = round.entrySet().stream().filter(e -> !e.getValue().isEmpty() && e.getValue().stream().noneMatch(r -> r.broken.isEmpty())).map(Map.Entry::getKey).toList();
    }
    return res;
  }
  private record Guard(Atom atom, Set<Env> good, Set<Env> broken){}
  private List<Trial> repaired(Trial t){
    var good= t.good.stream().sorted(Comparator.comparing(e -> !t.isRich(e))).limit(40).toList();
    var broken= t.broken.stream().limit(60).toList();
    var names= t.law.names();
    var all= new ArrayList<Guard>();
    for (var a : source.conditions(t.law)){
      var p= premise(Law.tokens(a, names));
      if (p instanceof Premise.Unread){ continue; }
      var isTrue= good.stream().filter(e -> engine.decide(p, e).orElse(false)).collect(Collectors.toSet());
      if (isTrue.size() < 5 || isTrue.stream().filter(t::isRich).count() < 3){ continue; }
      var isFalse= broken.stream().filter(e -> !engine.decide(p, e).orElse(true)).collect(Collectors.toSet());
      if (!isFalse.isEmpty()){ all.add(new Guard(a, isTrue, isFalse)); }
    }
    var best= Comparator.<Guard,Integer>comparing(g -> -g.good.size());
    var one= all.stream().filter(g -> g.broken.size() == broken.size()).sorted(best).map(Guard::atom).toList();
    var kept= one.stream().filter(a -> !(a instanceof Atom.Fact f && f.op().name().equals("< holds") && one.stream().anyMatch(b -> b instanceof Atom.Fact g && g.op().name().equals("≤ holds") && g.terms().equals(f.terms())))).limit(2).map(List::of).toList();
    var res= new ArrayList<>(kept);
    if (one.isEmpty()){
      var pairs= new ArrayList<Map.Entry<Integer,List<Atom>>>();
      for (int i= 0; i < all.size(); i += 1){ for (int j= i + 1; j < all.size(); j += 1){
        var a= all.get(i);
        var b= all.get(j);
        var isEnough= broken.stream().allMatch(e -> a.broken.contains(e) || b.broken.contains(e));
        var both= isEnough ? (int)a.good.stream().filter(b.good::contains).count() : 0;
        if (both >= 5){ pairs.add(Map.entry(both, List.of(a.atom, b.atom))); }
      } }
      pairs.stream().sorted(Comparator.comparing(e -> -e.getKey())).limit(1).forEach(e -> res.add(e.getValue()));
    }
    return res.stream().map(as -> {
      var law= t.law.with(as.toArray(Atom[]::new));
      guards.put(law, as.size());
      return trial(law);
    }).toList();
  }
  ///Every fact is needed: without it the law does not hold.
  private List<Trial> smaller(List<Trial> good){
    var todo= good;
    var res= new LinkedHashMap<String,Trial>();
    while (!todo.isEmpty()){
      var next= todo.stream().collect(Collectors.toMap(t -> t, t -> IntStream.range(0, t.law.facts().size()).mapToObj(t.law::without).map(this::trial).filter(Trial::isRead).toList(), (a, _) -> a, LinkedHashMap::new));
      var fresh= next.values().stream().flatMap(List::stream).distinct().filter(t -> t.good.isEmpty() && t.broken.isEmpty()).toList();
      search(fresh, 3, 6000, 8);
      next.forEach((t, ls) -> { if (ls.stream().noneMatch(this::isGood)){ res.putIfAbsent(text(t.law), t); } });
      todo = next.values().stream().flatMap(List::stream).filter(this::isGood).distinct().filter(t -> !res.containsKey(text(t.law))).toList();
    }
    return List.copyOf(res.values());
  }
  private String shown(Trial t){
    var broken= t.broken.stream().min(Comparator.<Env,Integer>comparing(Env::size).thenComparing(Env::toString));
    var of= Optional.ofNullable(guardOf.get(t.law)).flatMap(g -> g.broken.stream().min(Comparator.comparing(Env::size)).map(e -> "\n  Without the condition: "+values(g, e))).orElse("");
    var story= new Written(d, printer, totals).of(t.law);
    return story+"\n  "+t.good.size()+" examples, "+t.rich(t.good)+" different"+(t.unknown.isEmpty() ? "" : ", "+t.unknown.size()+" not decided")+(isLong ? ", score "+Math.round(score(t) * 10) / 10.0 : "")+of+broken.map(e -> "\n  "+t.broken.size()+" broken, for example "+values(t, e)).orElse("");
  }
  private String values(Trial t, Env e){ return t.law.vars().stream().map(v -> t.law.names().get(v).text()).filter(n -> e.get(n) != null).map(n -> n+" = "+(e.get(n).size() == 0 ? "empty" : printer.text(new Lexer(d.table()).of(Source.of("", e.get(n).toString()).line(0))))).collect(Collectors.joining(", ")); }
}
