package examples;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiPredicate;
import java.util.function.Consumer;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import model.Design;
import model.Kind;
import model.Section;
import model.Section.*;
import model.Token;

///Decides if a law follows from other ones in a few steps: a small prover, that misses many proofs.
record Rules(BiPredicate<List<Token>,String> canBe, Map<List<Token>,Set<String>> characters, Map<String,Boolean> forms, Set<Op> totals){
  Rules(BiPredicate<List<Token>,String> canBe){ this(canBe, new IdentityHashMap<>(), new HashMap<>(), new HashSet<>()); }
  private Set<String> characters(List<Token> ts){ return characters.computeIfAbsent(ts, _ -> ts.stream().filter(t -> !(t instanceof Token.Meta)).map(Token::text).collect(Collectors.toSet())); }
  ///A quick answer: the characters of the pattern are in the text.
  private boolean canMatch(List<Token> pattern, List<Token> text){ return pattern.size() <= text.size() + 2 && characters(text).containsAll(characters(pattern)); }
  record Rule(List<List<Token>> facts, List<Token> goal){
    static Rule of(Law l){ var ts= l.lines(); return new Rule(ts.subList(0, ts.size() - 1), l.require() instanceof Law.Atom.Exists ? Stream.concat(Stream.of(new Token.Char("exists", null)), ts.getLast().stream()).toList() : ts.getLast()); }
    static Rule of(List<List<Token>> facts, List<Token> goal){
      var sum= facts.stream().filter(f -> f.size() == 5 && f.get(1).is("+") && f.get(3).is("≡") && f.getLast() instanceof Token.Meta m && (m.nonTerminal().equals("ℤ") || m.nonTerminal().equals("ℕ"))).findFirst();
      if (sum.isPresent()){
        var env= Map.<String,List<Token>>of(sum.get().getLast().text(), sum.get().subList(0, 3));
        return of(facts.stream().filter(f -> f != sum.get()).map(f -> put(f, env)).toList(), put(goal, env));
      }
      return new Rule(facts.stream().filter(f -> !isTrivial(f)).map(Rules::plain).toList(), Rules.plain(goal));
    }
    private static boolean isTrivial(List<Token> f){ return f.size() == 3 && f.get(1).is("=") && f.getFirst().is(f.getLast().text()); }
    private Set<String> free(){ var known= names(facts.stream().flatMap(List::stream)); return names(goal.stream().filter(t -> !known.contains(t.text()))); }
    ///P gives Q, so not Q gives not P, when the other facts hold.
    Stream<Rule> back(){
      if (goal.getFirst().is("exists")){ return Stream.of(); }
      return IntStream.range(0, facts.size()).filter(i -> facts.size() == 1 || !facts.get(i).stream().anyMatch(t -> t.is("≡"))).mapToObj(i -> {
        var others= IntStream.range(0, facts.size()).filter(j -> j != i).mapToObj(facts::get).toList();
        var kept= names(Stream.concat(goal.stream(), others.stream().flatMap(List::stream)));
        var end= negated(facts.get(i)).stream().<Token>map(t -> t instanceof Token.Meta m && !kept.contains(m.text()) ? new Token.Wild(m.nonTerminal(), null) : t).toList();
        return new Rule(Stream.concat(Stream.of(negated(goal)), others.stream()).toList(), end);
      });
    }
  }
  static Set<String> names(Stream<Token> ts){ var res= new LinkedHashSet<String>(); ts.filter(t -> t instanceof Token.Meta).forEach(t -> res.add(t.text())); return res; }
  private static List<Token> negated(List<Token> ts){
    var at= ts.getFirst().is("not") ? -1 : IntStream.range(0, ts.size()).filter(i -> ts.get(i) instanceof Token.Reserved && (ts.get(i).is("≠") || ts.get(i).is("="))).findFirst().orElse(-1);
    if (at != -1){ return Stream.of(ts.subList(0, at), List.<Token>of(new Token.Reserved(ts.get(at).is("=") ? "≠" : "=", null)), ts.subList(at + 1, ts.size())).flatMap(List::stream).toList(); }
    return ts.getFirst().is("not") ? ts.subList(2, ts.size() - 1) : Stream.of(Stream.<Token>of(new Token.Reserved("not", null), new Token.Char("(", null)), ts.stream(), Stream.<Token>of(new Token.Char(")", null))).flatMap(s -> s).toList();
  }
  ///The texts in the holes of the operation.
  private List<List<List<Token>>> arguments(Op o, List<Token> text){
    var res= new ArrayList<List<List<Token>>>();
    var pattern= IntStream.range(0, o.text().size()).<Token>mapToObj(i -> o.text().get(i) instanceof Token.Meta m ? new Token.Meta(m.nonTerminal(), 60 + i, "", null) : o.text().get(i)).toList();
    match(pattern, 0, text, 0, Map.of(), env -> res.add(pattern.stream().filter(t -> t instanceof Token.Meta).map(t -> env.get(t.text())).toList()));
    return res;
  }
  ///A relation holds only when the premises hold, if no other Notation is about the same texts.
  Stream<Rule> inverted(List<Rule> notations, List<Op> ops){
    return ops.stream().filter(o -> !o.isFunction()).flatMap(o -> {
      var all= notations.stream().flatMap(r -> arguments(o, r.goal).stream().limit(1).map(as -> Map.entry(r, as))).toList();
      return all.stream().filter(e -> isLinear(e.getKey().goal) && all.stream().allMatch(x -> x == e || areApart(x.getValue(), e.getValue()))).map(Map.Entry::getKey);
    }).flatMap(r -> r.facts.stream().filter(f -> names(r.goal.stream()).containsAll(names(f.stream()))).map(f -> new Rule(List.of(r.goal), f)));
  }
  private static boolean isLinear(List<Token> ts){ return ts.stream().noneMatch(t -> t instanceof Token.Seq) && names(ts.stream()).size() == ts.stream().filter(t -> t instanceof Token.Meta).count(); }
  private static boolean areApart(List<List<Token>> a, List<List<Token>> b){ return IntStream.range(0, a.size()).anyMatch(i -> !names(a.get(i)).isEmpty() && !names(b.get(i)).isEmpty() && names(a.get(i)).stream().noneMatch(names(b.get(i))::contains)); }
  private static Set<String> names(List<Token> ts){ return ts.stream().filter(t -> t instanceof Token.Char && !t.text().matches("[\\[\\](){},]")).map(Token::text).collect(Collectors.toSet()); }
  ///The Notations, or the Stories, with no sequence of lines.
  static List<Rule> of(Design plain, boolean isStory){
    var sections= plain.files().stream().flatMap(f -> f.sections().stream()).toList();
    var res= new ArrayList<Rule>();
    for (var s : sections){
      if (!isStory && s instanceof Notation n && n.premises().stream().noneMatch(p -> p.tokens().isEmpty()) && (n.conclusion().getLast().is("holds") || n.conclusion().stream().anyMatch(t -> t.is("≝")))){ either(n.premises().stream().map(Section.Premise::tokens).toList()).forEach(ps -> res.add(built(ps, n.conclusion()))); }
      if (isStory && s instanceof Story t && t.block().kind() == Kind.Story){ res.addAll(story(sections, t)); }
    }
    return List.copyOf(res);
  }
  ///One list of premises for each side of the first "or".
  private static Stream<List<List<Token>>> either(List<List<Token>> premises){
    var at= IntStream.range(0, premises.size()).filter(i -> !premises.get(i).getFirst().is("not") && premises.get(i).stream().anyMatch(t -> t.is("or"))).findFirst();
    if (at.isEmpty()){ return Stream.of(premises); }
    var p= premises.get(at.getAsInt());
    var cuts= Stream.of(IntStream.of(-1), IntStream.range(0, p.size()).filter(i -> p.get(i).is("or")), IntStream.of(p.size())).flatMapToInt(s -> s).toArray();
    return IntStream.range(1, cuts.length).mapToObj(i -> { var res= new ArrayList<>(premises); res.set(at.getAsInt(), p.subList(cuts[i - 1] + 1, cuts[i])); return List.copyOf(res); });
  }
  ///A premise as "R = star(_R)" says the form of a metavariable of the conclusion.
  private static Rule built(List<List<Token>> premises, List<Token> goal){
    var form= premises.stream().filter(p -> p.size() > 2 && p.getFirst() instanceof Token.Meta && p.get(1).is("=") && p.stream().skip(2).noneMatch(t -> t.is(p.getFirst().text()))).findFirst();
    if (form.isEmpty()){ return Rule.of(premises, goal); }
    var env= Map.of(form.get().getFirst().text(), wilds(form.get().subList(2, form.get().size())));
    return built(premises.stream().filter(p -> p != form.get()).map(p -> put(p, env)).toList(), put(goal, env));
  }
  ///One rule for each line that must hold. The lines of a Terminology with one case are the lines of the Story.
  static List<Rule> story(List<Section> all, Story s){
    if (s.steps().stream().anyMatch(p -> p.tokens().isEmpty() || p.keyword().startsWith("action") && !p.tokens().getFirst().is("$none"))){ return List.of(); }
    var facts= s.steps().stream().filter(p -> p.keyword().equals("fact")).map(Step::tokens).toList();
    return s.steps().stream().filter(p -> p.keyword().equals("after") || p.keyword().equals("require")).flatMap(p -> cases(all, p.tokens()).stream().map(ls -> {
      var isExists= ls.getLast().stream().anyMatch(t -> t instanceof Token.Wild) && !ls.getLast().getFirst().is("not") || ls.size() == 1 && !names(p.tokens().stream()).containsAll(names(ls.getFirst().stream()));
      var before= names(ls.subList(0, ls.size() - 1).stream().flatMap(List::stream));
      isExists &= !before.containsAll(names(ls.getLast().stream().filter(t -> !names(p.tokens().stream()).contains(t.text()))));
      var goal= isExists ? exists(ls.getLast(), names(p.tokens().stream())) : ls.getLast();
      return Rule.of(Stream.concat(facts.stream(), ls.subList(0, ls.size() - 1).stream()).toList(), goal);
    })).toList();
  }
  private static List<Token> exists(List<Token> ts, Set<String> known){
    var goal= ts.stream().<Token>map(t -> t instanceof Token.Meta m && !known.contains(m.text()) ? new Token.Wild(m.nonTerminal(), null) : t).toList();
    return Stream.concat(Stream.of(new Token.Char("exists", null)), negated(goal).stream()).toList();
  }
  private static List<List<List<Token>>> cases(List<Section> all, List<Token> line){
    var res= all.stream().filter(s -> s instanceof Story t && t.block().kind() == Kind.Terminology).map(s -> (Story)s).flatMap(t -> {
      var env= new HashMap<String,List<Token>>();
      var isSame= t.head().size() == line.size() && IntStream.range(0, line.size()).allMatch(i -> t.head().get(i) instanceof Token.Meta m ? line.get(i) instanceof Token.Meta n && n.nonTerminal().equals(m.nonTerminal()) && env.put(m.text(), List.of(n)) == null : t.head().get(i).is(line.get(i).text()));
      return isSame ? Stream.of(t.steps().stream().map(p -> put(p.tokens(), env)).toList()) : Stream.of();
    }).toList();
    return res.size() == 1 ? res : List.of(List.of(line));
  }
  private static List<Token> put(List<Token> ts, Map<String,List<Token>> env){ return ts.stream().flatMap(t -> t instanceof Token.Meta && env.containsKey(t.text()) ? env.get(t.text()).stream() : Stream.of(t)).toList(); }
  private static String key(List<Token> ts){ return String.join(" ", ts.stream().map(Token::text).toList()); }
  private static final int most= 30;
  boolean follows(Rule r, List<Rule> rules){
    var known= new HashMap<String,List<Token>>();
    r.facts.forEach(f -> learn(known, f));
    results(r.goal, known);
    var goal= r.goal;
    var forward= rules.stream().filter(x -> x.facts.size() <= 2 && x.free().isEmpty() && !x.goal.getFirst().is("exists")).toList();
    for (int i= 0; i < 2 && known.size() < most; i += 1){
      var found= new ArrayList<List<Token>>();
      var state= List.copyOf(known.values());
      forward.stream().filter(x -> x.facts.stream().allMatch(f -> state.stream().anyMatch(t -> canMatch(f, t)))).forEach(x -> all(x.facts, state, Map.of(), env -> { if (found.size() < most){ found.add(put(x.goal, env)); } }));
      found.forEach(f -> learn(known, f));
      goal = merged(known, goal);
    }
    var state= List.copyOf(known.values());
    var end= goal;
    if (state.stream().anyMatch(s -> covers(s, end)) || isSame(end)){ return true; }
    var res= new boolean[1];
    var axioms= rules.stream().filter(x -> x.facts.isEmpty()).toList();
    var target= Stream.of(end, flipped(end)).distinct().toList();
    rules.forEach(x -> target.forEach(g -> { if (!res[0] && canMatch(x.goal, g)){ match(x.goal, 0, g, 0, Map.of(), env -> { if (!res[0]){ all(x.facts.stream().filter(f -> !isAxiom(axioms, put(f, env))).toList(), state, env, _ -> res[0] = true); } }); } }));
    return res[0];
  }
  private boolean isAxiom(List<Rule> axioms, List<Token> text){
    var res= new boolean[1];
    axioms.stream().filter(a -> canMatch(a.goal, text)).forEach(a -> match(a.goal, 0, text, 0, Map.of(), _ -> res[0] = true));
    return res[0];
  }
  ///A function that always has a result has one here.
  private void results(List<Token> goal, Map<String,List<Token>> known){
    var at= sign(goal);
    if (at == -1 || !goal.get(at).is("≡")){ return; }
    totals.forEach(o -> match(plain(o.text()), 0, Stream.of(goal.subList(0, at + 1), result(o)).flatMap(List::stream).toList(), 0, Map.of(), _ -> learn(known, Stream.of(goal.subList(0, at + 1), result(o)).flatMap(List::stream).toList())));
  }
  private static List<Token> plain(List<Token> ts){ return ts.stream().map(t -> t.is("≝") ? new Token.Char("≡", null) : t).toList(); }
  private static List<Token> result(Op o){
    var ts= o.text();
    var from= IntStream.range(0, ts.size()).filter(i -> ts.get(i).is("≝")).findFirst().getAsInt();
    return ts.subList(from + 1, ts.size()).stream().<Token>map(t -> t instanceof Token.Meta m ? new Token.Meta(m.nonTerminal(), 80, "", null) : t).toList();
  }
  private static boolean isSame(List<Token> goal){ return key(flipped(goal)).equals(key(goal)) && !flipped(goal).isEmpty() && sign(goal) != -1 && !goal.get(sign(goal)).is("≠"); }
  private static int sign(List<Token> ts){ return ts.getFirst().is("not") || ts.getFirst().is("exists") ? -1 : IntStream.range(0, ts.size()).filter(i -> ts.get(i).is("≡") || ts.get(i).is("=") || ts.get(i).is("≠")).findFirst().orElse(-1); }
  private static List<Token> flipped(List<Token> ts){ var at= sign(ts); return at == -1 ? ts : Stream.of(ts.subList(at + 1, ts.size()), List.of(ts.get(at)), ts.subList(0, at)).flatMap(List::stream).toList(); }
  private static void learn(Map<String,List<Token>> known, List<Token> f){ known.putIfAbsent(key(f), f); known.putIfAbsent(key(flipped(f)), flipped(f)); }
  ///A text of the state with a wildcard says something about all the texts.
  private boolean covers(List<Token> s, List<Token> goal){
    if (key(s).equals(key(goal))){ return true; }
    var res= new boolean[1];
    if (s.getFirst().is("not") && s.stream().anyMatch(t -> t instanceof Token.Wild)){ match(wilds(s), 0, goal, 0, frozen(s), _ -> res[0] = true); }
    return res[0];
  }
  private static List<Token> wilds(List<Token> s){ return IntStream.range(0, s.size()).<Token>mapToObj(i -> s.get(i) instanceof Token.Wild w ? new Token.Meta(w.nonTerminal(), 90 + i, "", null) : s.get(i)).toList(); }
  private static Map<String,List<Token>> frozen(List<Token> s){ var res= new HashMap<String,List<Token>>(); s.stream().filter(t -> t instanceof Token.Meta).forEach(t -> res.put(t.text(), List.of(t))); return res; }
  ///The same operation has one result, so its two names are the same.
  private static List<Token> merged(Map<String,List<Token>> known, List<Token> goal){
    for (var a : List.copyOf(known.values())){ for (var b : List.copyOf(known.values())){
      var at= sign(a);
      var isSameLeft= at != -1 && !a.get(at).is("≠") && a.size() == b.size() && at > 0 && key(a.subList(0, at + 1)).equals(key(b.subList(0, at + 1)));
      if (!isSameLeft){ continue; }
      var diff= IntStream.range(at + 1, a.size()).filter(i -> !a.get(i).is(b.get(i).text())).toArray();
      if (diff.length != 1 || !(a.get(diff[0]) instanceof Token.Meta x) || !(b.get(diff[0]) instanceof Token.Meta y) || a.size() - at > 4){ continue; }
      var env= Map.<String,List<Token>>of(y.text(), List.of(x));
      var old= List.copyOf(known.values());
      known.clear();
      old.forEach(f -> learn(known, put(f, env)));
      return merged(known, put(goal, env));
    } }
    return goal;
  }
  private void all(List<List<Token>> facts, List<List<Token>> state, Map<String,List<Token>> env, Consumer<Map<String,List<Token>>> out){
    if (facts.isEmpty()){ out.accept(env); return; }
    var rest= facts.subList(1, facts.size());
    state.stream().filter(s -> canMatch(facts.getFirst(), s)).forEach(s -> match(facts.getFirst(), 0, s, 0, env, e -> all(rest, state, e, out)));
  }
  private void match(List<Token> p, int i, List<Token> ts, int j, Map<String,List<Token>> env, Consumer<Map<String,List<Token>>> out){
    if (i == p.size()){ if (j == ts.size()){ out.accept(env); } return; }
    if (!(p.get(i) instanceof Token.Meta m)){ if (j < ts.size() && p.get(i).is(ts.get(j).text())){ match(p, i + 1, ts, j + 1, env, out); } return; }
    var old= env.get(m.text());
    if (old != null){ if (j + old.size() <= ts.size() && key(ts.subList(j, j + old.size())).equals(key(old))){ match(p, i + 1, ts, j + old.size(), env, out); } return; }
    for (int to= j; to <= ts.size(); to += 1){
      var part= ts.subList(j, to);
      if (part.stream().mapToInt(t -> Builtin.depth(t.text())).sum() != 0 || !isA(part, m.nonTerminal())){ continue; }
      var next= new HashMap<>(env);
      next.put(m.text(), part);
      match(p, i + 1, ts, to, next, out);
    }
  }
  private boolean isA(List<Token> part, String nonTerminal){
    if (part.size() == 1 && part.getFirst() instanceof Token.Meta m && m.nonTerminal().equals(nonTerminal)){ return true; }
    return part.stream().noneMatch(t -> t instanceof Token.Reserved || t instanceof Token.Seq || t.is("holds") || t.is("≡")) && forms.computeIfAbsent(nonTerminal+" "+String.join(" ", part.stream().map(t -> t instanceof Token.Meta m ? m.nonTerminal()+"'" : t.text()).toList()), _ -> canBe.test(part, nonTerminal));
  }
}
