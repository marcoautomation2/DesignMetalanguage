package examples;

import java.util.List;
import java.util.Optional;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import examples.Law.Sort;
import model.Section;
import model.Section.Signature;
import model.Token;

///A Signature: a relation, or a function whose last hole is the result.
record Op(Section section, List<Token> text, List<Sort> sorts, boolean isFunction){
  static Optional<Op> of(Signature s){
    var ts= s.text();
    if (!ts.stream().allMatch(t -> t instanceof Token.Char || t instanceof Token.Meta m && m.index().matches("[0-9]*"))){ return Optional.empty(); }
    var at= IntStream.range(0, ts.size()).filter(i -> ts.get(i).is("≝")).findFirst();
    var isFunction= at.isPresent();
    if (isFunction && !isUnit(ts.subList(at.getAsInt() + 1, ts.size()))){ return Optional.empty(); }
    if (!isFunction && !ts.getLast().is("holds")){ return Optional.empty(); }
    return Optional.of(new Op(s, ts, IntStream.range(0, ts.size()).filter(i -> ts.get(i) instanceof Token.Meta).mapToObj(i -> sort(ts, i)).toList(), isFunction));
  }
  private static boolean isUnit(List<Token> ts){ return ts.size() == 1 || ts.size() == 3 && ts.get(1) instanceof Token.Meta && Law.close.containsKey(ts.getFirst().text()); }
  private static Sort sort(List<Token> ts, int i){
    var isAlone= i > 0 && i + 1 < ts.size() && !ts.get(i - 1).text().isEmpty() && ts.get(i + 1).is(Law.close.getOrDefault(ts.get(i - 1).text(), " "));
    return new Sort(((Token.Meta)ts.get(i)).nonTerminal(), isAlone ? ts.get(i - 1).text() : "");
  }
  int size(){ return sorts.size(); }
  Sort out(){ return sorts.getLast(); }
  IntStream holes(){ return IntStream.range(0, size()); }
  ///The holes that are not the result.
  List<Integer> inputs(){ return IntStream.range(0, isFunction ? size() - 1 : size()).boxed().toList(); }
  Stream<Token> characters(){ return text.stream().filter(t -> t instanceof Token.Char); }
  String name(){ return String.join(" ", characters().map(Token::text).toList()); }
  @Override public String toString(){ return name(); }
}
