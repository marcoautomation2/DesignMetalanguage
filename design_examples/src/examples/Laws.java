package examples;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import examples.Law.*;
import examples.Law.Atom.*;
import examples.Law.Term.*;
import model.Design;
import model.Section;
import model.Section.*;
import model.Token;

///Writes the candidate laws of a design: the families are the usual ones of algebra, orders and transition systems.
final class Laws{
  ///The hole "out" is a text like the one of the hole "in", after a step.
  private record Move(Op op, int in, int out){}
  ///Some facts, the arguments with the sort of the result, and the result.
  private record Use(String name, List<Atom> facts, List<Term> inputs, List<Term> all, Term out, Op op){}
  private static final int most= 4;
  private int fresh= 0;
  private final Map<String,List<List<Token>>> productions= new LinkedHashMap<>();
  final List<Op> ops;
  private final Map<String,Op> preface;
  private final Map<String,Law> res= new LinkedHashMap<>();
  Laws(Design d){
    var own= d.files().stream().flatMap(f -> f.sections().stream()).toList();
    Stream.concat(own.stream(), d.preface().sections().stream().filter(s -> s instanceof Grammar g && g.rules().stream().anyMatch(r -> r instanceof Productions p && p.nonTerminal().equals("TypedStr")))).flatMap(s -> s instanceof Grammar g ? g.rules().stream() : Stream.of()).forEach(r -> { if (r instanceof Productions p){ productions.computeIfAbsent(p.nonTerminal(), _ -> new ArrayList<>()).addAll(p.alternatives()); } });
    ops = ops(own).toList();
    preface = ops(d.preface().sections()).filter(o -> List.of("+ ≝", "- ≝", "* ≝", "≤ holds", "< holds").contains(o.name())).collect(Collectors.toMap(Op::name, o -> o));
  }
  private static Stream<Op> ops(List<Section> all){ return all.stream().flatMap(s -> s instanceof Signature g ? Op.of(g).stream() : Stream.of()); }
  List<Law> all(){
    ops.forEach(this::one);
    var functions= ops.stream().filter(Op::isFunction).toList();
    for (var f : ops){ for (var u : uses(f)){ for (var g : ops){ compose(u, g); keeps(u, g); } } }
    for (var u : joins()){ for (var g : ops){ keeps(u, g); } }
    for (var f : functions){ for (var r : ops){ monotone(r, f); } for (var g : functions){ lattice(f, g); } }
    Stream.concat(functions.stream(), preface.values().stream().filter(Op::isFunction)).forEach(f -> functions.forEach(g -> { if (f != g && f.name().equals(g.name())){ ops.forEach(r -> related(r, f, g)); } }));
    predicates();
    for (var p : ops){ for (var q : ops){ if (p != q){ implies(p, q); } } }
    productions.forEach((n, as) -> as.forEach(a -> ops.forEach(o -> algebra(n, a, o))));
    ops.forEach(this::sequential);
    functions.forEach(f -> ops.forEach(o -> consume(f, o)));
    return List.copyOf(res.values());
  }
  private void add(String family, List<Atom> facts, Atom require){
    if (facts.contains(require)){ return; }
    var law= new Law(family, facts.stream().distinct().toList(), require);
    res.putIfAbsent(law.lines().toString().replaceAll("Meta\\[|at=null|Char\\[", ""), law);
  }
  private Var v(Sort s){ return new Var(s, fresh++); }
  private List<Term> fresh(Op o){ return o.sorts().stream().<Term>map(this::v).toList(); }
  private static List<Term> set(List<Term> ts, int i, Term t){ var res= new ArrayList<>(ts); res.set(i, t); return List.copyOf(res); }
  private static Fact fact(Op o, List<Term> ts){ return new Fact(o, ts); }
  ///Every text of the first sort is a text of the second one.
  private boolean isSub(Sort a, Sort b){
    if (a.equals(b) || a.isNumber() && b.equals(new Sort("ℤ", ""))){ return true; }
    var own= productions.getOrDefault(a.nonTerminal(), List.of());
    if (b.isNumber() && a.open().isEmpty() && own.size() == 1 && own.getFirst().size() == 1 && own.getFirst().getFirst() instanceof Token.Meta m && isSub(new Sort(m.nonTerminal(), ""), b)){ return true; }
    return b.open().isEmpty() && !a.equals(b) && productions.getOrDefault(b.nonTerminal(), List.of()).stream().anyMatch(p -> switch(p.size()){
      case 1 -> p.getFirst() instanceof Token.Meta m && !m.nonTerminal().equals(b.nonTerminal()) && isSub(a, new Sort(m.nonTerminal(), ""));
      case 3 -> p.get(1) instanceof Token.Meta m && a.equals(new Sort(m.nonTerminal(), p.getFirst().text()));
      default -> false;
    });
  }
  private boolean isSequence(Sort s){ return s.open().equals("[") && productions.getOrDefault(s.nonTerminal(), List.of()).stream().anyMatch(Laws::isSequence); }
  private static boolean isSequence(List<Token> p){ return IntStream.range(0, p.size()).anyMatch(i -> p.get(i) instanceof Token.Seq s && s.separator().isEmpty() && p.size() == 2 * i + 1); }
  private Term joined(Sort s, Term a, Term b){ return new Build(s, List.of(new Token.Meta(s.nonTerminal(), 0, "", null), new Token.Meta(s.nonTerminal(), 0, "", null)), List.of(a, b)); }
  private static Term text(Sort s, String... characters){ return new Build(s, Stream.of(characters).<Token>map(c -> new Token.Char(c, null)).toList(), List.of()); }
  private static Term sum(Term a, Term b){ return new Build(new Sort("ℤ", ""), List.of(new Token.Meta("ℤ", 0, "", null), new Token.Char("+", null), new Token.Meta("ℤ", 0, "", null)), List.of(a, b)); }
  ///The texts of the grammar with no metavariables, and the empty sequences.
  private List<Term> constants(Sort s){
    if (s.isNumber()){ return List.of(text(s, "0"), text(s, "1")); }
    if (isSequence(s)){ return List.of(text(s)); }
    if (!s.open().isEmpty()){ return List.of(); }
    var all= productions.getOrDefault(s.nonTerminal(), List.of());
    var closed= all.stream().filter(p -> p.stream().allMatch(t -> t instanceof Token.Char)).map(p -> text(s, p.stream().map(Token::text).toArray(String[]::new)));
    return Stream.concat(closed, all.stream().filter(p -> p.size() > 2 && p.getFirst().is("{") && p.stream().anyMatch(t -> t instanceof Token.Seq)).limit(1).map(_ -> text(s, "{", "}"))).toList();
  }
  private List<int[]> pairs(Op o, List<Integer> holes){ return holes.stream().flatMap(i -> holes.stream().filter(j -> i < j && o.sorts().get(i).equals(o.sorts().get(j))).map(j -> new int[]{i, j})).toList(); }
  private List<Move> moves(Op o){
    if (!o.isFunction()){ return pairs(o, o.inputs()).stream().map(p -> new Move(o, p[0], p[1])).toList(); }
    return o.inputs().stream().filter(i -> isSub(o.out(), o.sorts().get(i))).map(i -> new Move(o, i, o.size() - 1)).toList();
  }
  private void one(Op o){
    var xs= fresh(o);
    for (var p : pairs(o, o.inputs())){
      var i= p[0];
      var j= p[1];
      add("symmetric", List.of(fact(o, xs)), fact(o, set(set(xs, i, xs.get(j)), j, xs.get(i))));
      var same= set(xs, j, xs.get(i));
      if (o.isFunction()){ if (isSub(o.sorts().get(i), o.out())){ add("idempotent", List.of(), fact(o, set(same, o.size() - 1, xs.get(i)))); } continue; }
      add("reflexive", List.of(), fact(o, same));
      add("irreflexive", List.of(), new Not(fact(o, same)));
      var back= set(set(xs, i, xs.get(j)), j, xs.get(i));
      ///Any text after the first one is about the step, not about the order.
      if (j == o.size() - 1 && i == j - 1){
        add("asymmetric", List.of(fact(o, xs)), new Not(fact(o, back)));
        add("antisymmetric", List.of(fact(o, xs), fact(o, back)), new Same(xs.get(i), xs.get(j)));
        add("total order", List.of(new Not(fact(o, xs))), fact(o, back));
      }
      var z= v(o.sorts().get(j));
      add("transitive", List.of(fact(o, xs), fact(o, set(set(xs, i, xs.get(j)), j, z))), fact(o, set(xs, j, z)));
    }
    o.inputs().forEach(i -> constants(o.sorts().get(i)).forEach(k -> constant(o, xs, i, k)));
    if (!o.isFunction()){ deterministic(o); numbers(o); return; }
    add("total", List.of(), new Exists(fact(o, set(xs, o.size() - 1, new Wild(o.out())))));
    o.inputs().forEach(i -> { var x= v(o.sorts().get(i)); add("injective", List.of(fact(o, xs), fact(o, set(xs, i, x))), new Same(xs.get(i), x)); });
    moves(o).forEach(m -> self(m, xs));
    var is= o.inputs().stream().filter(i -> isSub(o.out(), o.sorts().get(i))).toList();
    pairs(o, is).forEach(p -> associative(o, xs, p[0], p[1]));
  }
  private void constant(Op o, List<Term> xs, int i, Term k){
    var ks= set(xs, i, k);
    if (!o.isFunction()){ add("constant", List.of(), fact(o, ks)); add("constant", List.of(), new Not(fact(o, ks))); return; }
    var out= o.size() - 1;
    o.inputs().stream().filter(j -> j != i && o.sorts().get(j).equals(o.out())).forEach(j -> add("neutral", List.of(), fact(o, set(ks, out, xs.get(j)))));
    if (o.sorts().get(i).equals(o.out())){ add("absorbing", List.of(), fact(o, set(ks, out, k))); }
    constants(o.out()).forEach(z -> add("constant", List.of(), fact(o, set(ks, out, z))));
  }
  ///What comes after a character is a result of what is before.
  private void deterministic(Op o){
    var holes= IntStream.range(0, o.text().size()).filter(i -> o.text().get(i) instanceof Token.Meta).boxed().toList();
    for (int k= 1; k < o.size(); k += 1){
      var from= k;
      var isArrow= o.text().subList(holes.get(k - 1) + 1, holes.get(k)).stream().anyMatch(t -> !t.text().matches("[\\[\\](){},]"));
      if (!isArrow){ continue; }
      var xs= fresh(o);
      var ys= o.holes().mapToObj(i -> i < from ? xs.get(i) : v(o.sorts().get(i))).toList();
      IntStream.range(k, o.size()).forEach(i -> add(i == from ? "deterministic" : "injective", List.of(fact(o, xs), fact(o, ys)), new Same(xs.get(i), ys.get(i))));
      IntStream.range(k, o.size()).forEach(i -> {
        var y= v(o.sorts().get(i));
        add(i == from ? "deterministic" : "injective", List.of(fact(o, xs), fact(o, set(xs, i, y))), new Same(xs.get(i), y));
        if (o.size() > from + 1){ add("total", List.of(), new Exists(fact(o, set(xs, i, new Wild(o.sorts().get(i)))))); }
      });
      add("total", List.of(), new Exists(fact(o, o.holes().mapToObj(i -> i < from ? xs.get(i) : new Wild(o.sorts().get(i))).toList())));
    }
  }
  private void numbers(Op o){
    var xs= fresh(o);
    var less= preface.get("≤ holds");
    var all= o.inputs().stream().filter(i -> isSub(o.sorts().get(i), less.sorts().getFirst())).toList();
    all.forEach(i -> all.stream().filter(j -> !j.equals(i)).forEach(j -> add("order", List.of(fact(o, xs)), fact(less, List.of(xs.get(i), xs.get(j))))));
    if (o.text().size() < 3 || !o.text().get(1).is("∈")){ return; }
    var y= v(o.sorts().getFirst());
    add("unique", List.of(fact(o, xs), fact(o, set(xs, 0, y))), new Same(xs.getFirst(), y));
  }
  private void self(Move m, List<Term> xs){
    var o= m.op;
    var again= set(xs, m.in, xs.get(m.out));
    add("unchanged", List.of(), fact(o, set(xs, m.out, xs.get(m.in))));
    add("idempotent", List.of(fact(o, xs)), fact(o, again));
    add("involution", List.of(fact(o, xs)), fact(o, set(again, m.out, xs.get(m.in))));
    var others= o.inputs().stream().filter(i -> i != m.in).toList();
    if (others.isEmpty()){ return; }
    var ys= fresh(o);
    var z= v(o.out());
    var w= v(o.out());
    add("any order", List.of(fact(o, xs), fact(o, set(set(ys, m.in, xs.get(m.out)), m.out, z)), fact(o, set(set(ys, m.in, xs.get(m.in)), m.out, w))), fact(o, set(set(xs, m.in, w), m.out, z)));
    for (int bits= 1; bits < 1 << others.size(); bits += 1){
      var mask= bits;
      var next= o.holes().mapToObj(i -> others.contains(i) && (mask >> others.indexOf(i) & 1) == 0 ? xs.get(i) : ys.get(i)).toList();
      add("last wins", List.of(fact(o, xs), fact(o, set(set(next, m.in, xs.get(m.out)), m.out, z))), fact(o, set(set(next, m.in, xs.get(m.in)), m.out, z)));
    }
  }
  private void associative(Op o, List<Term> xs, int i, int j){
    var out= o.size() - 1;
    var c= v(o.sorts().get(j));
    var left= v(o.out());
    var right= v(o.out());
    var facts= List.<Atom>of(fact(o, xs), fact(o, set(set(set(xs, i, xs.get(out)), j, c), out, left)), fact(o, set(set(set(xs, i, xs.get(j)), j, c), out, right)));
    add("associative", facts, fact(o, set(set(xs, j, right), out, left)));
  }
  private void lattice(Op f, Op g){
    if (f == g || !f.sorts().equals(g.sorts()) || f.size() != 3 || !f.sorts().stream().allMatch(f.out()::equals)){ return; }
    var xs= fresh(f);
    add("absorption", List.of(fact(g, xs)), fact(f, List.of(xs.get(0), xs.get(2), xs.get(0))));
    var a= v(f.out()); var b= v(f.out()); var c= v(f.out()); var d= v(f.out());
    add("distributive", List.of(fact(g, xs), fact(f, List.of(a, xs.get(2), b)), fact(f, List.of(a, xs.get(0), c)), fact(f, List.of(a, xs.get(1), d))), fact(g, List.of(c, d, b)));
  }
  ///The functions, and the relations that go from a text to another one of the same sort.
  private List<Use> uses(Op o){
    var xs= fresh(o);
    if (!o.isFunction()){ return moves(o).stream().flatMap(m -> steps(o, xs, m).stream().map(ts -> new Use("step", List.of(fact(o, ts)), List.of(ts.get(m.in)), ts, ts.get(m.out), o))).toList(); }
    return List.of(new Use("result", List.of(fact(o, xs)), o.inputs().stream().filter(i -> isSub(o.out(), o.sorts().get(i)) || isSub(o.sorts().get(i), o.out())).map(xs::get).toList(), xs.subList(0, o.size() - 1), xs.getLast(), o));
  }
  ///The step for any event, and the step for each event with no metavariables.
  private List<List<Term>> steps(Op o, List<Term> xs, Move m){
    var res= new ArrayList<List<Term>>(List.of(xs));
    o.inputs().stream().filter(i -> i != m.in && i != m.out && !o.sorts().get(i).isNumber() && o.sorts().get(i).open().isEmpty()).forEach(i -> constants(o.sorts().get(i)).stream().limit(3).forEach(k -> res.add(set(xs, i, k))));
    o.inputs().stream().filter(i -> i != m.in && i != m.out && o.sorts().get(i).open().isEmpty()).forEach(i -> built(o.sorts().get(i)).limit(3).forEach(k -> res.add(set(xs, i, k))));
    return res;
  }
  ///The constructors of the grammar. A part with only one constructor is built too.
  private Stream<Term> built(Sort s){
    return productions.getOrDefault(s.nonTerminal(), List.of()).stream().filter(p -> p.size() > 1 && p.stream().noneMatch(t -> t instanceof Token.Seq || t.is(s.nonTerminal())) && p.stream().anyMatch(t -> t instanceof Token.Meta)).map(p -> new Build(s, p, p.stream().filter(t -> t instanceof Token.Meta).map(t -> part(new Sort(((Token.Meta)t).nonTerminal(), ""))).toList()));
  }
  private Term part(Sort s){
    if (s.nonTerminal().matches("[nmkij]")){ return v(new Sort("ℕ", "")); }
    return productions.getOrDefault(s.nonTerminal(), List.of()).size() == 1 ? built(s).findFirst().orElseGet(() -> v(s)) : v(s);
  }
  private List<Use> joins(){
    return ops.stream().flatMap(o -> o.sorts().stream()).filter(this::isSequence).distinct().map(s -> {
      var xs= List.<Term>of(v(s), v(s));
      return new Use("join", List.of(), xs, xs, joined(s, xs.getFirst(), xs.getLast()), null);
    }).toList();
  }
  ///The result goes in one hole of the operation g, and the other holes have the arguments that gave the result.
  private void compose(Use u, Op g){
    if (g == u.op && !g.isFunction()){ return; }
    for (var p : g.inputs()){
      if (!isSub(u.out.sort(), g.sorts().get(p)) || u.out.sort().isNumber() != g.sorts().get(p).isNumber()){ continue; }
      var rows= List.of(List.<Term>of());
      for (var q : g.holes().boxed().toList()){
        var some= q.equals(p) ? List.of(u.out) : u.all.stream().filter(t -> t != u.out && isSub(t.sort(), g.sorts().get(q))).toList();
        var all= some.isEmpty() && !(g.isFunction() && q == g.size() - 1) ? List.<Term>of(v(g.sorts().get(q))) : some;
        rows = rows.stream().flatMap(r -> all.stream().map(t -> Stream.concat(r.stream(), Stream.of(t)).toList())).limit(most).toList();
      }
      rows.forEach(r -> add(g.isFunction() ? "round trip" : "result", u.facts, fact(g, r)));
      if (!g.isFunction()){ rows.forEach(r -> add("result", u.facts, new Not(fact(g, r)))); }
      if (!g.isFunction() || g == u.op){ continue; }
      constants(g.out()).forEach(k -> rows(u, g, p).forEach(r -> add("result", u.facts, fact(g, set(r, g.size() - 1, k)))));
    }
  }
  private List<List<Term>> rows(Use u, Op g, int p){
    var rows= List.of(List.<Term>of());
    for (var q : g.holes().boxed().toList()){
      var some= q.equals(p) ? List.of(u.out) : u.all.stream().filter(t -> t != u.out && isSub(t.sort(), g.sorts().get(q))).toList();
      var all= some.isEmpty() || q == g.size() - 1 ? List.<Term>of(v(g.sorts().get(q))) : some;
      rows = rows.stream().flatMap(r -> all.stream().map(t -> Stream.concat(r.stream(), Stream.of(t)).toList())).limit(most).toList();
    }
    return rows;
  }
  private static Stream<Atom> also(List<Atom> facts, Stream<? extends Atom> more){ return Stream.concat(facts.stream(), more); }
  ///What holds for the arguments holds for the result, and the other way around.
  private void keeps(Use u, Op p){
    for (var h : p.inputs()){
      var from= u.inputs.stream().filter(t -> isSub(t.sort(), p.sorts().get(h))).toList();
      if (!isSub(u.out.sort(), p.sorts().get(h)) || from.isEmpty()){ continue; }
      var o= fresh(p);
      var after= fact(p, set(o, h, u.out));
      if (p != u.op || p.isFunction()){ add("keeps", also(u.facts, from.stream().map(x -> fact(p, set(o, h, x)))).toList(), after); }
      if (p != u.op && !p.isFunction()){ from.forEach(x -> add("reflects", also(u.facts, Stream.of(after)).toList(), fact(p, set(o, h, x)))); }
      if (p.isFunction()){ measure(u, p, h, from, o); }
      if (!p.isFunction() && from.size() == 1){ upTo(u, p, h, from.getFirst(), o); }
    }
  }
  ///The type of the result is smaller than the type of the argument.
  private void upTo(Use u, Op p, int h, Term x, List<Term> o){
    for (var j : p.inputs()){
      if (j == h || p.sorts().get(j).isNumber()){ continue; }
      var next= v(p.sorts().get(j));
      var facts= also(u.facts, Stream.of(fact(p, set(o, h, x)), fact(p, set(set(o, h, u.out), j, next)))).toList();
      ops.stream().filter(r -> !r.isFunction() && r != p && r.size() == 2).flatMap(r -> pairs(r, r.inputs()).stream().filter(_ -> r.sorts().getFirst().equals(p.sorts().get(j))).map(_ -> r)).forEach(r -> { add("keeps", facts, fact(r, List.of(next, o.get(j)))); add("keeps", facts, fact(r, List.of(o.get(j), next))); });
    }
  }
  private void measure(Use u, Op m, int h, List<Term> from, List<Term> o){
    var out= m.size() - 1;
    var isAlone= m.inputs().stream().filter(i -> m.sorts().get(i).equals(m.sorts().get(h))).count() == 1;
    var ks= from.stream().<Term>map(_ -> v(m.out())).toList();
    var before= also(u.facts, IntStream.range(0, from.size()).mapToObj(i -> fact(m, set(set(o, h, from.get(i)), out, ks.get(i))))).toList();
    var after= set(o, h, u.out);
    var k= v(m.out());
    if (m.out().isNumber()){
      var less= preface.get("≤ holds");
      var all= also(before, Stream.of(fact(m, set(after, out, k)))).toList();
      ks.forEach(x -> { add("measure", all, fact(less, List.of(k, x))); add("measure", all, fact(less, List.of(x, k))); });
      ks.forEach(x -> { add("measure", before, fact(m, set(after, out, sum(x, text(m.out(), "1"))))); add("measure", all, new Same(k, x)); });
      var back= also(u.facts, Stream.of(fact(m, set(after, out, k)))).toList();
      if (ks.size() == 1){ add("measure", back, fact(m, set(set(o, h, from.getFirst()), out, sum(k, text(m.out(), "1"))))); }
      u.all.stream().flatMap(Term::vars).filter(n -> ks.size() == 1 && n.sort().equals(m.out())).distinct().forEach(n -> { add("amount", before, fact(m, set(after, out, sum(ks.getFirst(), n)))); add("amount", back, fact(m, set(set(o, h, from.getFirst()), out, sum(k, n)))); });
      if (ks.size() == 2){ add("homomorphism", before, fact(m, set(after, out, sum(ks.getFirst(), ks.getLast())))); }
    }
    if (ks.size() == 2 && isSequence(m.out())){ add("homomorphism", before, fact(m, set(after, out, joined(m.out(), ks.getFirst(), ks.getLast())))); }
    ops.stream().filter(g -> g.isFunction() && g.out().equals(m.out())).forEach(g -> {
      if (ks.size() == 2 && isAlone){ pairs(g, g.inputs()).stream().filter(p -> g.size() == 3 && isSub(m.out(), g.sorts().get(p[0]))).forEach(_ -> add("homomorphism", also(before, Stream.of(fact(g, List.of(ks.getFirst(), ks.getLast(), k)))).toList(), fact(m, set(after, out, k)))); }
      if (ks.size() == 1){ g.inputs().stream().filter(p -> isSub(m.out(), g.sorts().get(p))).forEach(p -> commutes(u, m, g, p, before, after, ks.getFirst(), k)); }
    });
  }
  ///Doing m and then g is the same as doing the operation of u and then m.
  private void commutes(Use u, Op m, Op g, int p, List<Atom> before, List<Term> after, Term x, Term k){
    var extra= Stream.concat(u.all.stream(), after.stream().limit(m.size() - 1)).filter(t -> t != u.out && !u.inputs.contains(t)).distinct().toList();
    var others= g.inputs().stream().filter(q -> q != p).toList();
    if (!others.stream().allMatch(q -> extra.stream().anyMatch(t -> isSub(t.sort(), g.sorts().get(q))))){ return; }
    var row= g.holes().mapToObj(q -> q == p ? x : q == g.size() - 1 ? k : extra.stream().filter(t -> isSub(t.sort(), g.sorts().get(q))).findFirst().get()).toList();
    add("commutes", also(before, Stream.of(fact(g, row))).toList(), fact(m, set(after, m.size() - 1, k)));
  }
  private void monotone(Op r, Op f){
    if (r.isFunction()){ return; }
    for (var p : pairs(r, r.inputs())){ for (var i : f.inputs()){
      if (!isSub(r.sorts().get(p[0]), f.sorts().get(i))){ continue; }
      var rs= fresh(r);
      var xs= set(fresh(f), i, rs.get(p[0]));
      var y= v(f.out());
      var facts= List.<Atom>of(fact(r, rs), fact(f, xs), fact(f, set(set(xs, i, rs.get(p[1])), f.size() - 1, y)));
      Stream.concat(ops.stream(), Stream.of(preface.get("≤ holds"))).filter(q -> !q.isFunction()).forEach(q -> pairs(q, q.inputs()).stream().filter(e -> isSub(f.out(), q.sorts().get(e[0]))).forEach(e -> {
        var o= q == r ? rs : fresh(q);
        add("monotone", facts, fact(q, set(set(o, e[0], xs.getLast()), e[1], y)));
        add("monotone", facts, fact(q, set(set(o, e[0], y), e[1], xs.getLast())));
      }));
    } }
  }
  ///The relation goes from the arguments of f and g to their results.
  private void related(Op r, Op f, Op g){
    if (r.isFunction() || f.size() != g.size()){ return; }
    for (var i : r.inputs()){ for (var j : r.inputs()){
      if (i.equals(j) || !f.sorts().stream().allMatch(s -> isSub(s, r.sorts().get(i))) || !g.sorts().stream().allMatch(s -> isSub(s, r.sorts().get(j))) || r.sorts().get(i).equals(r.sorts().get(j))){ continue; }
      var o= fresh(r);
      var xs= fresh(f);
      var ys= fresh(g);
      var facts= f.holes().mapToObj(k -> (Atom)fact(r, set(set(o, i, xs.get(k)), j, ys.get(k)))).toList();
      add("related", Stream.concat(Stream.of(fact(f, xs), fact(g, ys)), facts.stream().limit(facts.size() - 1)).toList(), facts.getLast());
    } }
  }
  private void predicates(){
    ops.stream().flatMap(o -> o.sorts().stream()).distinct().forEach(s -> {
      var x= v(s);
      var all= ops.stream().flatMap(o -> o.inputs().stream().filter(i -> o.sorts().get(i).equals(s)).flatMap(i -> about(o, i, x))).toList();
      for (var p : all){ for (var q : all){
        if (p.op() == q.op()){ continue; }
        var hidden= new Fact(p.op(), p.terms().stream().map(t -> t instanceof Wild w ? v(w.sort()) : t).toList());
        if (q.terms().stream().noneMatch(t -> t instanceof Wild)){ add("implies", List.of(hidden), q); if (!p.op().isFunction()){ add("implies", List.of(new Not(p)), q); } }
        if (!q.op().isFunction() && ops.indexOf(p.op()) < ops.indexOf(q.op())){ add("implies", List.of(hidden), new Not(q)); }
      } }
    });
  }
  ///The facts about one text: the other holes have a constant or a wildcard.
  private Stream<Fact> about(Op o, int i, Term x){
    var others= o.holes().filter(j -> j != i).boxed().toList();
    var wild= o.holes().<Term>mapToObj(j -> j == i ? x : new Wild(o.sorts().get(j))).toList();
    var one= others.size() != 1 ? Stream.<Fact>of() : constants(o.sorts().get(others.getFirst())).stream().limit(o.sorts().get(others.getFirst()).isNumber() ? 1 : 3).map(k -> fact(o, set(wild, others.getFirst(), k)));
    return o.isFunction() ? one : Stream.concat(Stream.of(fact(o, wild)), one);
  }
  ///Two operations with the same sorts, in any order.
  private void implies(Op p, Op q){
    if (p.size() != q.size() || p.size() < 2 || p.isFunction() != q.isFunction()){ return; }
    var xs= fresh(p);
    var rows= List.of(List.<Term>of());
    for (var s : q.sorts()){ rows = rows.stream().flatMap(r -> xs.stream().filter(x -> x.sort().equals(s) && !r.contains(x)).map(x -> Stream.concat(r.stream(), Stream.of(x)).toList())).limit(most).toList(); }
    rows.forEach(r -> { add("implies", List.of(fact(p, xs)), fact(q, r)); if (!q.isFunction()){ add("implies", List.of(fact(p, xs)), new Not(fact(q, r))); } });
  }
  ///The constructor of a grammar, seen by an operation.
  private void algebra(String n, List<Token> c, Op o){
    if (c.stream().anyMatch(t -> t instanceof Token.Seq) || c.size() < 2){ return; }
    var s= new Sort(n, "");
    var metas= c.stream().filter(t -> t instanceof Token.Meta).map(t -> (Token.Meta)t).toList();
    var at= IntStream.range(0, metas.size()).filter(i -> metas.get(i).nonTerminal().equals(n)).boxed().toList();
    for (var h : o.inputs()){
      if (!o.sorts().get(h).nonTerminal().equals(n)){ continue; }
      var xs= fresh(o);
      var in= metas.stream().<Term>map(m -> v(new Sort(m.nonTerminal(), ""))).toList();
      java.util.function.Function<List<Term>,Term> build= as -> new Build(s, c, as);
      java.util.function.BiConsumer<Term,Term> same= (a, b) -> { add("algebra", List.of(fact(o, set(xs, h, a))), fact(o, set(xs, h, b))); if (!o.isFunction()){ add("algebra", List.of(fact(o, set(xs, h, b))), fact(o, set(xs, h, a))); } };
      if (at.size() == 1){
        var once= build.apply(in);
        var x= in.get(at.getFirst());
        same.accept(build.apply(set(in, at.getFirst(), once)), once);
        same.accept(build.apply(set(in, at.getFirst(), once)), x);
      }
      if (at.size() != 2){ continue; }
      var i= at.getFirst();
      var j= at.getLast();
      var x= in.get(i);
      var y= in.get(j);
      same.accept(build.apply(in), build.apply(set(set(in, i, y), j, x)));
      same.accept(build.apply(set(in, j, x)), x);
      constants(s).forEach(k -> { same.accept(build.apply(set(in, i, k)), y); same.accept(build.apply(set(in, j, k)), x); same.accept(build.apply(set(in, i, k)), k); same.accept(build.apply(set(in, j, k)), k); });
      var z= v(s);
      if (metas.size() == 2){ same.accept(build.apply(List.of(build.apply(List.of(x, y)), z)), build.apply(List.of(x, build.apply(List.of(y, z))))); }
    }
  }
  ///One step for each part is the same as one step for the parts together.
  private void sequential(Op o){
    for (var m : moves(o)){ for (var h : o.inputs()){
      if (h == m.in || h == m.out){ continue; }
      var s= o.sorts().get(h);
      var a= v(s);
      var b= v(s);
      var parts= new ArrayList<Term>();
      if (isSequence(s)){ parts.add(joined(s, a, b)); }
      productions.getOrDefault(s.nonTerminal(), List.of()).stream().filter(c -> s.open().isEmpty() && c.stream().noneMatch(t -> t instanceof Token.Seq) && c.stream().filter(t -> t instanceof Token.Meta).map(t -> ((Token.Meta)t).nonTerminal()).toList().equals(List.of(s.nonTerminal(), s.nonTerminal()))).forEach(c -> parts.add(new Build(s, c, List.of(a, b))));
      var xs= fresh(o);
      var last= v(o.sorts().get(m.out));
      var facts= List.<Atom>of(fact(o, set(xs, h, a)), fact(o, set(set(set(xs, m.in, xs.get(m.out)), m.out, last), h, b)));
      parts.forEach(p -> add("sequential", facts, fact(o, set(set(xs, m.out, last), h, p))));
    } }
  }
  ///One step on the first element, and then the operation on the rest, is the same as the operation on all of them.
  private void consume(Op f, Op o){
    for (var m : moves(f)){ for (var c : f.inputs()){ for (var h : o.inputs()){ for (var s : o.inputs()){
      var sort= o.sorts().get(s);
      var isElement= isSequence(sort) && productions.get(sort.nonTerminal()).stream().anyMatch(p -> isSequence(p) && p.size() == 3 && p.getFirst() instanceof Token.Meta e && f.sorts().get(c).equals(new Sort(e.nonTerminal(), "")));
      if (!isElement || c == m.in || h.equals(s) || !o.sorts().get(h).equals(f.out())){ continue; }
      var xs= fresh(f);
      var ys= fresh(o);
      var all= new Build(sort, List.of(new Token.Meta(f.sorts().get(c).nonTerminal(), 0, "", null), new Token.Meta(sort.nonTerminal(), 0, "", null)), List.of(xs.get(c), ys.get(s)));
      var after= fact(o, set(ys, h, xs.get(m.out)));
      var before= fact(o, set(set(ys, h, xs.get(m.in)), s, all));
      add("sequential", List.of(fact(f, xs), after), before);
      add("sequential", List.of(fact(f, xs), before), after);
    } } } }
  }
  ///The facts that can be added to a law: they talk about its metavariables.
  List<Atom> conditions(Law l){
    var vars= l.inputs();
    var res= new ArrayList<Atom>();
    ops.stream().filter(o -> !o.isFunction()).forEach(o -> {
      var rows= List.of(List.<Term>of());
      for (var s : o.sorts()){ rows = rows.stream().flatMap(r -> vars.stream().filter(x -> isSub(x.sort(), s) && !r.contains(x)).map(x -> Stream.concat(r.stream(), Stream.of((Term)x)).toList())).limit(12).toList(); }
      rows.stream().map(r -> fact(o, r)).forEach(f -> { res.add(f); res.add(new Not(f)); });
    });
    for (var a : vars){ for (var b : vars){
      if (a.id() < b.id() && a.sort().equals(b.sort())){ res.add(new Different(a, b)); }
      if (a != b && a.sort().isNumber() && b.sort().isNumber()){ res.add(fact(preface.get("< holds"), List.of(a, b))); res.add(fact(preface.get("≤ holds"), List.of(a, b))); }
    } }
    vars.forEach(a -> constants(a.sort()).forEach(k -> res.add(new Different(a, k))));
    vars.stream().filter(a -> a.sort().nonTerminal().equals("ℤ") && a.sort().isNumber()).forEach(a -> res.add(fact(preface.get("≤ holds"), List.of(text(a.sort(), "0"), a))));
    l.vars().stream().filter(a -> !vars.contains(a) && a.sort().isNumber()).forEach(a -> res.add(new Different(a, text(a.sort(), "0"))));
    return res.stream().filter(a -> !l.facts().contains(a) && !a.equals(l.require()) && !a.equals(l.require() instanceof Fact f ? new Not(f) : null)).toList();
  }
}
