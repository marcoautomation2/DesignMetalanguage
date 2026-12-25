package examples;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Random;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import forms.CheckForms;
import forms.Desugared;
import model.Design;
import model.Kind;
import model.Section;
import model.Section.*;
import model.Source;
import model.Token;
import parser.Lexer;
import parser.Parser;
import printer.Printer;

///Writes again the Stories about Notations with a metavariable in the place of a literal, or without one fact.
final class General{
  ///The text of every line, its keyword, and the changes from the Story of the author.
  private record Version(Story from, List<Line> lines, List<Change> changes){
    String text(Printer p){ return "Story:\n"+lines.stream().map(l -> (char)('A' + lines.stream().map(Line::stage).filter(c -> c < l.stage).distinct().count())+" "+l.keyword+" "+p.text(l.tokens)).collect(Collectors.joining("\n")); }
    ///A condition can be already there, with its sides in the other order.
    private boolean isNew(List<Token> c){ return lines.stream().noneMatch(l -> l.tokens.size() == 3 && c.size() == 3 && l.tokens.get(1).is("≠") && l.tokens.getFirst().is(c.getLast().text()) && l.tokens.getLast().is(c.getFirst().text())); }
    Version put(Change c){ return new Version(from, Stream.concat(c.condition.stream().filter(this::isNew).map(ts -> new Line(first(), "fact", ts)), lines.stream().map(l -> l.with(l.tokens.stream().map(t -> t.is(c.literal) ? c.meta : t).toList()))).toList(), Stream.concat(changes.stream(), Stream.of(c)).toList()); }
    private char first(){ var l= lines.getFirst(); return l.keyword.equals("fact") ? l.stage : (char)(l.stage - 1); }
    Version drop(int i){ return new Version(from, IntStream.range(0, lines.size()).filter(j -> j != i).mapToObj(lines::get).toList(), changes); }
  }
  private record Line(char stage, String keyword, List<Token> tokens){ Line with(List<Token> ts){ return new Line(stage, keyword, ts); } }
  ///The condition can be empty.
  private record Change(String literal, Token.Meta meta, List<List<Token>> condition){}
  private record Result(Version version, Search search){
    ///A result that is not a sum is often not decided: it is not an example.
    boolean holds(){ return search.broken().isEmpty() && search.unknown == 0 && search.examples.size() >= 3; }
  }
  private final Design d;
  private final Printer printer;
  private final Map<String,List<String>> kinds= new LinkedHashMap<>();
  General(Design d){
    this.d = d;
    printer = new Printer(new Lexer(d.table()));
    d.files().stream().flatMap(f -> f.sections().stream()).forEach(s -> { if (s instanceof Grammar g){ g.rules().forEach(r -> { if (r instanceof Naming n){ n.names().forEach(c -> kinds.computeIfAbsent(c.text(), _ -> new ArrayList<>()).add(n.nonTerminal().text())); } }); } });
  }
  List<String> all(){
    var stories= d.files().stream().flatMap(f -> f.sections().stream()).flatMap(s -> s instanceof Story t && t.block().kind() == Kind.Story && isFormal(t) ? Stream.of(t) : Stream.of()).map(this::version).toList();
    var res= new ArrayList<String>();
    results(stories.stream().flatMap(this::fewer).toList()).stream().filter(Result::holds).filter(r -> r.search.examples.size() >= 12).forEach(r -> res.add(at(r.version)+": one \"fact\" is not needed. The Story holds in "+count(r)+" examples without it.\n"+r.version.text(printer)));
    var one= results(stories.stream().flatMap(this::singles).toList());
    var tried= results(one.stream().filter(r -> !r.holds() && !r.search.broken().isEmpty()).flatMap(this::repaired).toList());
    var good= Stream.concat(one.stream(), tried.stream()).filter(Result::holds).collect(Collectors.groupingBy(r -> r.version.from, LinkedHashMap::new, Collectors.toList()));
    var joint= results(good.entrySet().stream().flatMap(e -> prefixes(e.getKey(), e.getValue())).toList()).stream().filter(Result::holds).toList();
    good.forEach((s, rs) -> {
      var best= Stream.concat(rs.stream(), joint.stream().filter(r -> r.version.from == s)).max(Comparator.comparing(r -> r.version.changes.size())).get();
      res.add(at(best.version)+": "+best.version.changes.stream().map(this::shown).collect(Collectors.joining(", "))+". The Story holds in "+count(best)+" examples.\n"+best.version.text(printer));
    });
    one.stream().filter(r -> !r.holds() && !r.search.broken().isEmpty() && good.getOrDefault(r.version.from, List.of()).stream().noneMatch(g -> g.version.changes.getFirst().literal.equals(r.version.changes.getFirst().literal))).forEach(r -> near(r).ifPresent(res::add));
    return res;
  }
  private static int count(Result r){ return r.search.examples.size(); }
  private static String at(Version v){ var c= v.from.block().head().code(); return c.source().name()+" line "+(c.line() + 1); }
  private String shown(Change c){ return "\""+c.literal+"\" can be any "+c.meta.nonTerminal()+(c.condition.isEmpty() ? "" : " with "+c.condition.stream().map(printer::text).collect(Collectors.joining(" and "))); }
  ///Most values are good, and a value close to the literal is not.
  private Optional<String> near(Result r){
    var c= r.version.changes.getFirst();
    var good= r.search.examples.stream().filter(e -> r.search.all().stream().noneMatch(b -> b.env().equals(e))).map(e -> e.get(c.meta.text())).distinct().toList();
    var bad= r.search.all().stream().map(b -> b.env().get(c.meta.text())).distinct().sorted(Comparator.comparing(Txt::toString)).toList();
    if (good.size() < 3 || bad.size() > good.size()){ return Optional.empty(); }
    return Optional.of(at(r.version)+": \""+c.literal+"\" can be "+good.stream().limit(5).map(Txt::toString).collect(Collectors.joining(", "))+", but not "+bad.stream().limit(3).map(Txt::toString).collect(Collectors.joining(", "))+".");
  }
  private static boolean isFormal(Story s){ return s.steps().stream().allMatch(p -> !p.tokens().isEmpty() && (p.keyword().equals("fact") || p.keyword().equals("require"))); }
  private Version version(Story s){ return new Version(s, s.steps().stream().map(p -> new Line(p.stage(), p.keyword(), p.tokens())).toList(), List.of()); }
  private Stream<Version> fewer(Version v){ return IntStream.range(0, v.lines.size()).filter(i -> v.lines.get(i).keyword.equals("fact")).mapToObj(v::drop); }
  private static Stream<Token> tokens(Version v){ return v.lines.stream().flatMap(l -> l.tokens.stream()); }
  private Stream<Version> singles(Version v){
    return tokens(v).filter(t -> t instanceof Token.Char).map(Token::text).distinct().filter(l -> !isLimit(v, l)).flatMap(l -> kinds(l).map(n -> v.put(new Change(l, fresh(v, n), List.of()))));
  }
  ///A comparison with another number says less, or something else.
  private static boolean isLimit(Version v, String literal){ return v.lines.stream().anyMatch(l -> l.tokens.stream().anyMatch(t -> t.is(literal)) && l.tokens.stream().anyMatch(t -> t.text().matches("[<>≤≥]")) && l.tokens.getLast().is("holds")); }
  private Stream<String> kinds(String literal){
    var t= Txt.of(literal);
    if (Builtin.isInteger(t)){ return Stream.of(literal.startsWith("-") ? "ℤ" : "ℕ"); }
    if (Builtin.isString(t)){ return Stream.of("Str"); }
    return kinds.getOrDefault(literal, List.of()).stream();
  }
  private static Token.Meta fresh(Version v, String nonTerminal){ return new Token.Meta(nonTerminal, tokens(v).mapToInt(t -> t instanceof Token.Meta m && m.nonTerminal().equals(nonTerminal) ? m.primes() + 1 : 0).max().orElse(0), "", null); }
  ///The other literals of the same kind are often the limits.
  private Stream<Version> repaired(Result r){
    var c= r.version.changes.getFirst();
    var others= tokens(version(r.version.from)).filter(t -> t instanceof Token.Char && !t.is(c.literal) && kinds(t.text()).toList().equals(kinds(c.literal).toList())).map(Token::text).distinct().toList();
    var bad= r.search.all().stream().map(b -> b.env().get(c.meta.text())).distinct().toList();
    var good= r.search.examples.stream().map(e -> e.get(c.meta.text())).filter(t -> !bad.contains(t)).distinct().toList();
    if (good.size() < 3){ return Stream.of(); }
    var different= others.stream().filter(o -> bad.contains(Txt.of(o))).map(o -> List.<Token>of(c.meta, new Token.Reserved("≠", null), new Token.Char(o, null))).toList();
    var res= new ArrayList<List<List<Token>>>();
    if (!different.isEmpty() && different.size() == bad.size()){ res.add(different); }
    if (Builtin.isInteger(Txt.of(c.literal))){
      var limit= bad.stream().map(Txt::number).toList();
      var most= limit.stream().mapToLong(n -> n).max().getAsLong();
      var least= limit.stream().mapToLong(n -> n).min().getAsLong();
      if (good.stream().allMatch(t -> t.number() > most)){ res.add(List.of(compared(c.meta, ">", most))); }
      if (good.stream().allMatch(t -> t.number() < least)){ res.add(List.of(compared(c.meta, "<", least))); }
    }
    return res.stream().map(ts -> version(r.version.from).put(new Change(c.literal, c.meta, ts)));
  }
  private static List<Token> compared(Token.Meta m, String sign, long n){ return List.of(m, new Token.Char(sign, null), new Token.Char(""+n, null), new Token.Char("holds", null)); }
  ///All the first changes together, from the longest list.
  private Stream<Version> prefixes(Story s, List<Result> rs){
    var res= new ArrayList<Version>();
    var v= version(s);
    var done= new ArrayList<String>();
    var names= new HashMap<String,Token>();
    for (var r : rs){
      var c= r.version.changes.getFirst();
      if (done.contains(c.literal)){ continue; }
      done.add(c.literal);
      var meta= fresh(v, c.meta.nonTerminal());
      names.put(c.meta.text(), meta);
      v = v.put(new Change(c.literal, meta, c.condition.stream().map(ts -> ts.stream().map(t -> names.getOrDefault(t.text(), t)).toList()).toList()));
      names.remove(c.meta.text());
      names.put(c.literal, meta);
      if (done.size() > 1){ res.add(v); }
    }
    return res.stream();
  }
  private List<Result> results(List<Version> all){
    if (all.isEmpty()){ return List.of(); }
    var texts= all.stream().map(v -> v.text(printer)).toList();
    var correct= CheckForms.correct(d, last(joined(texts)));
    var sections= last(joined(texts));
    var kept= IntStream.range(0, all.size()).filter(i -> correct.contains(sections.get(i))).boxed().toList();
    if (kept.isEmpty()){ return List.of(); }
    var written= joined(kept.stream().map(texts::get).toList());
    var plain= Desugared.of(written);
    var random= new Random(0);
    var engine= new Engine(new Compiler(plain.design()), random, false);
    var sampler= new Sampler(engine, random);
    var ours= last(written);
    var searches= new HashMap<Section,Search>();
    plain.origin().forEach((s, o) -> { if (s instanceof Story t && t.block().kind() == Kind.Story && ours.contains(o)){ searches.put(o, new Search(engine, t, (Story)o)); } });
    for (int r= 1; r <= 4; r += 1){
      sampler.grow(r);
      searches.values().forEach(s -> s.run(sampler, 20_000));
    }
    searches.values().forEach(Search::again);
    return IntStream.range(0, kept.size()).filter(i -> searches.get(ours.get(i)).isRead()).mapToObj(i -> new Result(all.get(kept.get(i)), searches.get(ours.get(i)))).toList();
  }
  private Design joined(List<String> stories){ return Parser.of(Stream.concat(d.files().stream().map(Design.File::source), Stream.of(Source.of("general", String.join("\n\n", stories)))).toList()); }
  private static List<Section> last(Design d){ return d.files().getLast().sections(); }
}
