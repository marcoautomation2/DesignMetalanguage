package examples;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import examples.Law.Atom;
import examples.Law.Term;
import forms.CheckForms;
import model.Design;
import model.Source;
import model.Token;
import parser.Parser;
import printer.Printer;

///The text of a law as a person writes it: the result used once is written in its place.
record Written(Design d, Printer printer, Set<Op> totals){
  String of(Law l){
    var names= l.names();
    var last= l.facts().size();
    var lines= new ArrayList<>(l.lines());
    var flat= story(l, lines);
    for (int i= 0; i < last; i += 1){
      if (!(l.facts().get(i) instanceof Atom.Fact f) || !f.op().isFunction() || !(f.terms().getLast() instanceof Term.Var v)){ continue; }
      var name= names.get(v).text();
      var here= i;
      var used= IntStream.range(0, lines.size()).filter(j -> j != here && lines.get(j) != null).boxed().flatMap(j -> IntStream.range(0, lines.get(j).size()).filter(k -> lines.get(j).get(k).is(name)).mapToObj(k -> new int[]{j, k})).toList();
      if (used.size() != 1){ continue; }
      var j= used.getFirst()[0];
      var k= used.getFirst()[1];
      var ts= lines.get(j);
      var open= v.sort().open();
      var isAlone= open.isEmpty() || k > 0 && ts.get(k - 1).is(open) && ts.get(k + 1).is(Law.close.get(open));
      if (!isAlone || j == last && !totals.contains(f.op())){ continue; }
      var call= lines.get(i);
      var size= open.isEmpty() ? 0 : 1;
      var end= call.size() - 2 - 2 * size;
      if (!call.get(end).is("≡")){ continue; }
      lines.set(j, Stream.of(ts.subList(0, k - size), call.subList(0, end), ts.subList(k + 1 + size, ts.size())).flatMap(List::stream).toList());
      lines.set(i, null);
    }
    var res= story(l, lines);
    return isCorrect(res) ? res : flat;
  }
  private String story(Law l, List<List<Token>> lines){
    var isExists= l.require() instanceof Atom.Exists;
    var kept= renamed(lines.stream().filter(ts -> ts != null).toList());
    var last= kept.getLast();
    var res= "Story: //"+l.family()+"\n"+kept.stream().limit(kept.size() - 1).map(ts -> "A fact "+printer.text(ts)+"\n").collect(Collectors.joining())+(kept.size() == 1 ? "A" : "B")+" require ";
    if (!isExists){ return res+printer.text(last); }
    var body= last.subList(2, last.size() - 1);
    var name= name(body);
    return "Characters: "+name+"\n\nTerminology "+head(name, body)+":\nA fact "+printer.text(body)+"\n\n"+res+head(name, body);
  }
  ///All the operations that always have a result, in one Story.
  String total(List<Law> all){
    var bodies= all.stream().map(l -> l.lines().getLast()).map(ts -> ts.subList(2, ts.size() - 1)).toList();
    var names= new ArrayList<String>();
    bodies.forEach(b -> { var n= name(b); names.add(names.contains(n) ? n+(names.size() + 1) : n); });
    var heads= IntStream.range(0, bodies.size()).mapToObj(i -> "\n\nTerminology "+head(names.get(i), bodies.get(i))+":\nA fact "+printer.text(bodies.get(i))).collect(Collectors.joining());
    return "Characters: "+String.join(", ", names)+heads+"\n\nStory: //total\n"+IntStream.range(0, bodies.size()).mapToObj(i -> "A require "+head(names.get(i), bodies.get(i))).collect(Collectors.joining("\n"));
  }
  private static String name(List<Token> body){ return body.stream().filter(t -> t instanceof Token.Char && t.text().matches("[a-z][a-zA-Z]+") && !t.is("holds")).findFirst().map(t -> "can"+Character.toUpperCase(t.text().charAt(0))+t.text().substring(1)).orElse("hasResult"); }
  private static String head(String name, List<Token> body){ return name+"("+IntStream.range(0, body.size()).filter(i -> body.get(i) instanceof Token.Meta).mapToObj(i -> i > 0 && i + 1 < body.size() && body.get(i - 1).is("[") && body.get(i + 1).is("]") ? "["+body.get(i).text()+"]" : body.get(i).text()).distinct().collect(Collectors.joining(","))+")"; }
  private static List<List<Token>> renamed(List<List<Token>> lines){
    var names= new HashMap<String,Token>();
    var used= new HashMap<String,Integer>();
    lines.stream().flatMap(List::stream).forEach(t -> { if (t instanceof Token.Meta m && !names.containsKey(m.text())){ names.put(m.text(), new Token.Meta(m.nonTerminal(), used.merge(m.nonTerminal(), 1, Integer::sum) - 1, "", null)); } });
    return lines.stream().map(ts -> ts.stream().map(t -> names.getOrDefault(t.text(), t)).toList()).toList();
  }
  private boolean isCorrect(String story){
    var all= Parser.of(Stream.concat(d.files().stream().map(Design.File::source), Stream.of(Source.of("law", story))).toList());
    return CheckForms.correct(d, all.files().getLast().sections()).size() == all.files().getLast().sections().size();
  }
}
