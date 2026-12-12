import MinimalFibreObstruction

/-! Order obstruction to a comparison with a full rebuilt stage.
The inputs from the classifier construction are separated:
(1) many distinct object types over one label;
(2) finite restrictions of one composable sequence of labels.
No assumption of order reflection for those restrictions is made. -/
namespace MSFS.RestrictedMinima

structure Support where
  mem : Nat → Prop
  bounded : ∃ n, ∀ i, mem i → i ≤ n
  inhabited : ∃ i, mem i

def Support.sub (u v : Support) := ∀ i, u.mem i → v.mem i

def Support.single (i : Nat) : Support :=
  ⟨fun j => j = i, ⟨i, fun _ h => Nat.le_of_eq h⟩, i, rfl⟩

def Support.prefix (n : Nat) : Support :=
  ⟨fun j => j ≤ n, ⟨n, fun _ h => h⟩, n, Nat.le_refl n⟩

variable {X : Type u} {Y : Type v} {B : Type w} {D : Type z} {C : Type s}
variable {S : Stage X B} {T : Stage Y D} {c : X → D} {d : Y → C}

/-- The finite chains use the same labels and transition composites.
An arrow between restrictions acts on objects, preserving the label
up to equivalence. The codomain D already denotes equivalence classes. -/
structure Restrictions (T : Stage Y D) (label : Nat → D) where
  obj : Support → Y
  singleton : ∀ i, Mutual T (obj (Support.single i)) (T.point (label i))
  restrict : ∀ {u v}, Support.sub u v → T.reach (obj u) (obj v)
  evaluate : ∀ {u v}, T.reach (obj u) (obj v) →
    ∀ i, u.mem i → ∃ j, v.mem j ∧ label i = label j

def ContainsFiniteSubsets (S : Stage X B) :=
  ∃ f : Support → X, (∀ u v, S.reach (f u) (f v) ↔ Support.sub u v) ∧
    ∀ i, Minimal S (f (Support.single i))

/-- The order on all nonempty finite subsets is forced, including the
position of its singletons. No colimit of the infinite sequence is used. -/
theorem finite_subsets_forced (E : ClassComparison S T c d)
    (many : ∃ p : Nat → Y, (∀ i j, Mutual T (p i) (p j)) ∧
      ∀ i j, d (p i) = d (p j) → i = j)
    (realize : ∀ a : Nat → X, (∀ i j, Mutual S (a i) (a j)) →
      Nonempty (Restrictions T (fun i => c (a i)))) :
    ContainsFiniteSubsets S := by
  obtain ⟨p, together, distinct⟩ := many
  let a := fun i => E.back (p i)
  have both : ∀ i j, Mutual S (a i) (a j) :=
    fun i j => ⟨E.backs (together i j).1, E.backs (together i j).2⟩
  have inj : ∀ i j, c (a i) = c (a j) → i = j := by
    intro i j h
    have eq := E.send_congr h
    unfold a at eq
    rw [E.counit_class, E.counit_class] at eq
    exact distinct i j eq
  obtain ⟨R⟩ := realize a both
  refine ⟨fun u => E.back (R.obj u), ?_, ?_⟩
  · intro u v
    constructor
    · intro h i hi
      have arrow := T.trans (E.counit (R.obj u)).2
        (T.trans (E.sends h) (E.counit (R.obj v)).1)
      obtain ⟨j, hj, eq⟩ := R.evaluate arrow i hi
      exact (inj i j eq).symm ▸ hj
    · exact fun sub => E.backs (R.restrict sub)
  · intro i
    exact E.toComparison.symm.send_minimal ((minimal_iff _).mpr ⟨_, R.singleton i⟩)

def AscendingChainCondition (S : Stage X B) :=
  ∀ f : Nat → X, (∀ n, S.reach (f n) (f (n + 1))) →
    ∃ n, S.reach (f (n + 1)) (f n)

theorem ContainsFiniteSubsets.not_acc (h : ContainsFiniteSubsets S) :
    ¬ AscendingChainCondition S := by
  obtain ⟨f, order, _⟩ := h
  intro acc
  obtain ⟨n, rev⟩ := acc (fun n => f (Support.prefix n))
    (fun n => (order _ _).mpr (fun _ hi => Nat.le.step hi))
  exact Nat.not_succ_le_self n ((order _ _).mp rev (n + 1) (Nat.le_refl _))

/-- Arbitrarily many *distinct* minima meet below a common upper bound. -/
theorem ContainsFiniteSubsets.many_minima (h : ContainsFiniteSubsets S) (n : Nat) :
    ∃ x : X, ∃ g : Fin n → X, (∀ i, Minimal S (g i) ∧ S.reach (g i) x) ∧
      ∀ i j, S.reach (g i) (g j) → i = j := by
  obtain ⟨f, order, single⟩ := h
  refine ⟨f (Support.prefix n), fun i => f (Support.single i.val), ?_, ?_⟩
  · intro i
    refine ⟨single _, (order _ _).mpr ?_⟩
    intro j eq
    have hij : j = i.val := eq
    exact hij.symm ▸ Nat.le_of_lt i.isLt
  · intro i j e
    exact Fin.ext ((order _ _).mp e i.val rfl)

#print axioms finite_subsets_forced
#print axioms ContainsFiniteSubsets.not_acc
#print axioms ContainsFiniteSubsets.many_minima
end MSFS.RestrictedMinima
