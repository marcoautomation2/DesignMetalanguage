package examples;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import java.util.function.Function;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import examples.Law.Atom;
import model.Token;

///The examples of one law.
final class Trial{
  final Law law;
  final List<Premise> facts;
  final Premise require;
  private final List<Premise> refuted;
  final List<String> inputs;
  private final List<String> names;
  final Set<Env> good= new LinkedHashSet<>();
  final Set<Env> broken= new LinkedHashSet<>();
  final Set<Env> unknown= new HashSet<>();
  private int known= 0;
  ///Many texts are equal when the law holds.
  private final boolean isEqual;
  Trial(Law law, Function<List<Token>,Premise> premise){
    this.law = law;
    isEqual = law.require() instanceof Atom.Same;
    var all= law.lines().stream().map(premise).toList();
    facts = all.subList(0, all.size() - 1);
    require = all.getLast();
    refuted = refuted(law).stream().map(premise).toList();
    var names= law.names();
    this.names = law.vars().stream().map(v -> names.get(v).text()).toList();
    inputs = law.inputs().stream().filter(v -> !(law.require() instanceof Atom.Same s && s.right().equals(v))).map(v -> names.get(v).text()).toList();
  }
  boolean isRead(){ return Sampler.isRead(facts) && Sampler.isRead(List.of(require)); }
  Optional<Boolean> holds(Engine engine, Env env){
    var res= engine.decide(require, env);
    if (res.isEmpty() && !refuted.isEmpty()){ return engine.decide(50_000, () -> { var found= new boolean[1]; engine.premises(refuted, env, engine, _ -> found[0] = true); return found[0]; }).filter(b -> b).map(_ -> false); }
    return law.require() instanceof Atom.Exists ? res.map(b -> !b) : res;
  }
  ///The search can not say that a result is not equal to a sum, but it can say that two numbers are different.
  private static List<List<Token>> refuted(Law law){
    if (!(law.require() instanceof Atom.Fact f && f.op().isFunction() && f.terms().getLast() instanceof Law.Term.Build b && b.pattern().stream().anyMatch(t -> t.is("+")))){ return List.of(); }
    var ts= law.lines().getLast();
    var at= IntStream.range(0, ts.size()).filter(i -> ts.get(i).is("≡")).findFirst().getAsInt();
    var x= new Token.Meta("ℤ", 70, "", null);
    var y= new Token.Meta("ℤ", 71, "", null);
    return List.of(Stream.concat(ts.subList(0, at + 1).stream(), Stream.of(x)).toList(), Stream.concat(ts.subList(at + 1, ts.size()).stream(), Stream.of(ts.get(at), y)).toList(), List.of(x, new Token.Reserved("≠", null), y));
  }
  ///Stops early when the new solutions are all known examples.
  void run(Engine engine, Sampler sampler, long steps, int most){
    known = 0;
    sampler.repeat(steps, () -> {
      if (known >= 60 || broken.size() >= most && good.size() >= most || good.size() >= 3 * most){ return; }
      sampler.solution(facts, List.of(require)).ifPresent(e -> add(engine, e));
    });
  }
  ///The texts that break other laws are good arguments for this one.
  void run(Engine engine, Stream<Env> others){
    others.filter(e -> inputs.stream().allMatch(i -> e.get(i) != null)).map(e -> inputs.stream().reduce(Env.empty, (r, i) -> r.with(i, e.get(i)), (a, _) -> a)).distinct().limit(40).forEach(e -> {
      if (!broken.isEmpty()){ return; }
      var found= new ArrayList<Env>();
      engine.decide(2_000, () -> { engine.premises(facts, e, engine, found::add); return true; });
      found.stream().filter(f -> names.stream().allMatch(n -> f.get(n) != null)).limit(3).forEach(f -> add(engine, f));
    });
  }
  void add(Engine engine, Env e){
    known += 1;
    if (good.contains(e) || broken.contains(e) || !unknown.add(e)){ return; }
    known = 0;
    holds(engine, e).ifPresent(b -> { unknown.remove(e); (b ? good : broken).add(e); });
  }
  ///No argument is empty, the metavariables of the same nonterminal have different texts, and the texts are not all the smallest ones.
  boolean isRich(Env e){
    var texts= inputs.stream().map(e::get).toList();
    var isDifferent= isEqual || inputs.stream().allMatch(a -> inputs.stream().allMatch(b -> a.equals(b) || !a.replace("'", "").equals(b.replace("'", "")) || !e.get(a).equals(e.get(b))));
    return texts.stream().noneMatch(t -> t.size() == 0) && isDifferent && texts.stream().mapToInt(Txt::size).sum() > inputs.size();
  }
  ///No metavariable has nearly always the same text.
  boolean isVaried(){ return inputs.stream().allMatch(i -> good.stream().map(e -> e.get(i)).distinct().limit(3).count() == 3 || good.stream().map(e -> e.get(i)).allMatch(t -> t.size() == 1)); }
  long rich(Set<Env> all){ return all.stream().filter(this::isRich).count(); }
}
