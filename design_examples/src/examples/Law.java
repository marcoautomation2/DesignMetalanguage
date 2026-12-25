package examples;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import model.Section.Step;
import model.Token;

///A candidate Story: every value that satisfies the facts satisfies the last line.
///A line is flat: the result of each operation is a metavariable, so the search says which operation has no result.
record Law(String family, List<Atom> facts, Atom require){
  ///A metavariable, or a metavariable alone inside brackets, as in "[Runs]".
  record Sort(String nonTerminal, String open){
    boolean isNumber(){ return open.isEmpty() && (nonTerminal.equals("ℤ") || nonTerminal.equals("ℕ")); }
  }
  sealed interface Term{
    record Var(Sort sort, int id) implements Term{}
    ///A text of the sort: the metavariables of the pattern are replaced by the arguments.
    record Build(Sort sort, List<Token> pattern, List<Term> arguments) implements Term{}
    record Wild(Sort sort) implements Term{}
    Sort sort();
    default Stream<Var> vars(){ return switch(this){ case Var v -> Stream.of(v); case Build b -> b.arguments.stream().flatMap(Term::vars); case Wild _ -> Stream.of(); }; }
    default Term with(Var old, Term t){ return switch(this){ case Var v -> v.equals(old) ? t : v; case Build b -> new Build(b.sort, b.pattern, b.arguments.stream().map(a -> a.with(old, t)).toList()); case Wild w -> w; }; }
  }
  sealed interface Atom{
    ///One term for each hole of the operation. The last one of a function is the result.
    record Fact(Op op, List<Term> terms) implements Atom{}
    record Not(Fact fact) implements Atom{}
    record Same(Term left, Term right) implements Atom{}
    record Different(Term left, Term right) implements Atom{}
    ///There is a text for the wildcards of the fact.
    record Exists(Fact fact) implements Atom{}
    default List<Term> all(){ return switch(this){ case Fact f -> f.terms; case Not n -> n.fact.terms; case Same s -> List.of(s.left, s.right); case Different d -> List.of(d.left, d.right); case Exists e -> e.fact.terms; }; }
    default Stream<Term.Var> vars(){ return all().stream().flatMap(Term::vars); }
    default Atom map(java.util.function.UnaryOperator<Term> f){ return switch(this){
      case Fact a -> new Fact(a.op, a.terms.stream().map(f).toList());
      case Not n -> new Not((Fact)n.fact.map(f));
      case Same s -> new Same(f.apply(s.left), f.apply(s.right));
      case Different d -> new Different(f.apply(d.left), f.apply(d.right));
      case Exists e -> new Exists((Fact)e.fact.map(f));
    }; }
    default Optional<Op> used(){ return switch(this){ case Fact f -> Optional.of(f.op); case Not n -> Optional.of(n.fact.op); case Exists e -> Optional.of(e.fact.op); case Same _, Different _ -> Optional.empty(); }; }
  }
  Law with(Atom... more){ return new Law(family, Stream.concat(facts.stream(), Stream.of(more)).toList(), require); }
  Law without(int i){ return new Law(family, IntStream.range(0, facts.size()).filter(j -> j != i).mapToObj(facts::get).toList(), require); }
  Stream<Atom> atoms(){ return Stream.concat(facts.stream(), Stream.of(require)); }
  Set<Op> ops(){ return atoms().flatMap(a -> a.used().stream()).collect(Collectors.toCollection(LinkedHashSet::new)); }
  List<Term.Var> vars(){ return atoms().flatMap(Atom::vars).distinct().toList(); }
  ///The metavariables that are not the result of a function.
  List<Term.Var> inputs(){
    var results= facts.stream().flatMap(a -> a instanceof Atom.Fact f && f.op.isFunction() ? f.terms.getLast().vars() : Stream.of()).toList();
    return vars().stream().filter(v -> !results.contains(v)).toList();
  }
  ///The names of the metavariables: the first ones have fewer apostrophes.
  Map<Term.Var,Token.Meta> names(){
    var res= new HashMap<Term.Var,Token.Meta>();
    var used= new HashMap<String,Integer>();
    vars().forEach(v -> res.put(v, new Token.Meta(v.sort().nonTerminal(), used.merge(v.sort().nonTerminal(), 1, Integer::sum) - 1, "", null)));
    return res;
  }
  private static Token c(String text){ return new Token.Char(text, null); }
  static final Map<String,String> close= Map.of("", "", "[", "]", "{", "}");
  private static List<Token> inner(Term t, Map<Term.Var,Token.Meta> names){
    return switch(t){
      case Term.Var v -> List.of(names.get(v));
      case Term.Wild w -> List.of(new Token.Wild(w.sort().nonTerminal(), null));
      case Term.Build b -> {
        var next= b.arguments().iterator();
        yield b.pattern().stream().flatMap(p -> p instanceof Token.Meta m ? tokens(next.next(), new Sort(m.nonTerminal(), ""), names).stream() : Stream.of(p)).toList();
      }
    };
  }
  ///The text in a place of this sort. Inside of the same brackets only the content is needed.
  private static List<Token> tokens(Term t, Sort place, Map<Term.Var,Token.Meta> names){
    var res= inner(t, names);
    return t.sort().open().isEmpty() || t.sort().open().equals(place.open()) || t.sort().nonTerminal().equals(place.nonTerminal()) ? res : closed(res, t.sort().open());
  }
  private static List<Token> closed(List<Token> ts, String open){ return open.isEmpty() ? ts : Stream.of(Stream.of(c(open)), ts.stream(), Stream.of(c(close.get(open)))).flatMap(s -> s).toList(); }
  private static List<Token> side(Term t, Map<Term.Var,Token.Meta> names){ return closed(inner(t, names), t.sort().open()); }
  static List<Token> tokens(Atom a, Map<Term.Var,Token.Meta> names){
    return switch(a){
      case Atom.Fact f -> text(f, names);
      case Atom.Not n -> not(text(n.fact(), names));
      case Atom.Exists e -> not(text(e.fact(), names));
      case Atom.Same s -> joined(side(s.left(), names), new Token.Reserved("=", null), side(s.right(), names));
      case Atom.Different d -> joined(side(d.left(), names), new Token.Reserved("≠", null), side(d.right(), names));
    };
  }
  private static List<Token> joined(List<Token> a, Token t, List<Token> b){ return Stream.of(a.stream(), Stream.of(t), b.stream()).flatMap(s -> s).toList(); }
  private static List<Token> not(List<Token> ts){ return Stream.of(Stream.of(new Token.Reserved("not", null), c("(")), ts.stream(), Stream.of(c(")"))).flatMap(s -> s).toList(); }
  private static List<Token> text(Atom.Fact f, Map<Term.Var,Token.Meta> names){
    var res= new ArrayList<Token>();
    for (int i= 0, k= 0; i < f.op().text().size(); i += 1){
      var t= f.op().text().get(i);
      if (t instanceof Token.Meta){ res.addAll(tokens(f.terms().get(k), f.op().sorts().get(k), names)); k += 1; continue; }
      res.add(t.is("≝") ? c("≡") : t);
    }
    return List.copyOf(res);
  }
  List<List<Token>> lines(){ var n= names(); return atoms().map(a -> tokens(a, n)).toList(); }
  static Step step(List<Token> ts){ return new Step(null, 'A', "fact", Optional.empty(), ts, null); }
}
