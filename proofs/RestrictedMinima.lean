import Std

/-! Proposition prop:restricted-idem-sites. Reachability forgets which arrow
witnessed a comparison. Labels below are already object-equivalence classes
of the base. The manuscript derives the four point laws from classifier
morphisms and the initial object of each classifier domain. -/
namespace MSFS.RestrictedMinima

structure Stage (X : Type u) (B : Type v) where
  reach : X → X → Prop
  refl : ∀ x, reach x x
  trans : ∀ {x y z}, reach x y → reach y z → reach x z
  point : B → X
  seed : X → B
  below : ∀ x, reach (point (seed x)) x
  reverseAtPoint : ∀ {x b}, reach x (point b) → reach (point b) x
  distinguish : ∀ {b c}, reach (point b) (point c) → b = c

variable {X : Type u} {B : Type v} {Y : Type w} {D : Type z}
variable {S : Stage X B} {T : Stage Y D}

def Minimal (S : Stage X B) (x : X) := ∀ {y}, S.reach y x → S.reach x y
def Mutual (S : Stage X B) (x y : X) := S.reach x y ∧ S.reach y x

theorem minimal_iff (x : X) : Minimal S x ↔ ∃ b, Mutual S x (S.point b) := by
  constructor
  · intro h
    exact ⟨S.seed x, h (S.below x), S.below x⟩
  · rintro ⟨b, toPoint, fromPoint⟩ y hy
    exact S.trans toPoint (S.reverseAtPoint (S.trans hy toPoint))

theorem unique_label {x : X} {b c : B}
    (hb : Mutual S x (S.point b)) (hc : Mutual S x (S.point c)) : b = c :=
  S.distinguish (S.trans hb.2 hc.1)

/-- Data of terminal-domain probes at the initial object, without presupposing
that any point is minimal. A classifier morphism to a point identifies its
value on the initial object; a map out of a point is given by a compatible
object and its structural arrow to the reflector. -/
structure InitialProbes (X : Type u) (B : Type v) where
  reach : X → X → Prop
  refl : ∀ x, reach x x
  trans : ∀ {x y z}, reach x y → reach y z → reach x z
  point : B → X
  fibre : X → Type w
  zero : (x : X) → fibre x
  arrow : {x : X} → fibre x → fibre x → Prop
  initial : ∀ x z, arrow (zero x) z
  classifier : (x : X) → fibre x → B
  reflector : (x : X) → fibre x → fibre x
  point_value : ∀ b, classifier (point b) (zero (point b)) = b
  evaluate_to_point : ∀ {x b}, reach x (point b) → classifier x (zero x) = b
  from_object : ∀ x z, arrow z (reflector x z) → reach (point (classifier x z)) x

def InitialProbes.stage (P : InitialProbes X B) : Stage X B where
  reach := P.reach
  refl := P.refl
  trans := P.trans
  point := P.point
  seed := fun x => P.classifier x (P.zero x)
  below := fun x => P.from_object x (P.zero x) (P.initial x _)
  reverseAtPoint := by
    intro x b h
    rw [← P.evaluate_to_point h]
    exact P.from_object x (P.zero x) (P.initial x _)
  distinguish := by
    intro b c h
    exact (P.point_value b).symm.trans (P.evaluate_to_point h)

/-- The shadow of a site-level equivalence: the functors preserve existence
of arrows and the two equivalence components give arrows in both directions. -/
structure Comparison (S : Stage X B) (T : Stage Y D) where
  send : X → Y
  back : Y → X
  sends : ∀ {x y}, S.reach x y → T.reach (send x) (send y)
  backs : ∀ {x y}, T.reach x y → S.reach (back x) (back y)
  unit : ∀ x, Mutual S x (back (send x))
  counit : ∀ y, Mutual T (send (back y)) y

namespace Comparison

variable (E : Comparison S T)

def symm : Comparison T S where
  send := E.back
  back := E.send
  sends := E.backs
  backs := E.sends
  unit := fun y => (E.counit y).symm
  counit := fun x => (E.unit x).symm

theorem send_minimal {x} (h : Minimal S x) : Minimal T (E.send x) := by
  intro y hy
  have backBelow := S.trans (E.backs hy) (E.unit x).2
  exact T.trans (E.sends (h backBelow)) (E.counit y).1

def onLabels (b : B) := T.seed (E.send (S.point b))

theorem represents (b : B) : Mutual T (E.send (S.point b)) (T.point (E.onLabels b)) :=
  ⟨E.send_minimal (fun h => S.reverseAtPoint h) (T.below _), T.below _⟩

theorem labels_left (b : B) : E.symm.onLabels (E.onLabels b) = b := by
  apply S.distinguish
  exact S.trans (E.symm.represents (E.onLabels b)).2
    (S.trans (E.backs (E.represents b).2) (E.unit (S.point b)).2)

theorem labels_right (d : D) : E.onLabels (E.symm.onLabels d) = d :=
  E.symm.labels_left d

theorem labels_injective {b c : B} (h : E.onLabels b = E.onLabels c) : b = c := by
  rw [← E.labels_left b, ← E.labels_left c, h]

end Comparison

/-- A strict size obstruction in either direction suffices, even if the two
total types of classifier objects have the same cardinality. -/
theorem no_comparison_of_no_injection
    (obstruction : ∀ f : D → B, ¬ (∀ a b, f a = f b → a = b)) :
    ¬ Nonempty (Comparison S T) := by
  rintro ⟨E⟩
  exact obstruction E.symm.onLabels (fun _ _ h => E.symm.labels_injective h)

/-- The two-object manuscript example after taking arrow existence. On the
first site both objects are reachable from each other by actual functors.
On the second a path exists exactly when its two labels agree. -/
private def firstPair : Stage Bool Unit where
  reach := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial
  point := fun _ => false
  seed := fun _ => ()
  below := fun _ => trivial
  reverseAtPoint := fun _ => trivial
  distinguish := fun _ => rfl

private def secondPair : Stage Bool Bool where
  reach := Eq
  refl := fun _ => rfl
  trans := Eq.trans
  point := id
  seed := id
  below := fun _ => rfl
  reverseAtPoint := Eq.symm
  distinguish := fun h => h

theorem equal_size_counterexample : ¬ Nonempty (Comparison firstPair secondPair) := by
  apply no_comparison_of_no_injection
  intro f injective
  have h : false = true := injective false true (Subsingleton.elim _ _)
  cases h

/-- Cantor's diagonal argument, with no enumerability assumption on
predicates. This allows the strict-size obstruction to be used without a
cardinal arithmetic library. -/
theorem no_injection_predicates_nat (f : (Nat → Prop) → Nat) :
    ¬ (∀ a b, f a = f b → a = b) := by
  intro hinj
  let diag := fun n => ∃ t : Nat → Prop, f t = n ∧ ¬ t n
  have hn : ¬ diag (f diag) := by
    rintro ⟨t, ht, hneg⟩
    have same := hinj t diag ht
    subst t
    exact hneg ⟨diag, rfl, hneg⟩
  exact hn ⟨diag, rfl, hn⟩

theorem countable_base_obstruction (code : B → Nat) (rich : (Nat → Prop) → D)
    (hc : ∀ a b, code a = code b → a = b)
    (hr : ∀ a b, rich a = rich b → a = b) : ¬ Nonempty (Comparison S T) := by
  apply no_comparison_of_no_injection
  intro f hf
  exact no_injection_predicates_nat (fun p => code (f (rich p)))
    (fun a b h => hr a b (hf _ _ (hc _ _ h)))

/-! Powerset domains in the first classifier stage can be distinguished
internally: their atoms are the singletons, and any order isomorphism
injects the index set into that of the other powerset. -/
namespace Powerset

def Sub (p q : I → Prop) := ∀ i, p i → q i
def Atomic (p : I → Prop) :=
  (∃ i, p i) ∧ ∀ q, Sub q p → (∃ i, q i) → Sub p q
def one (i : I) (j : I) := j = i

theorem one_atomic (i : I) : Atomic (one i) := by
  refine ⟨⟨i, rfl⟩, ?_⟩
  rintro q h ⟨j, hj⟩ k hk
  have ji := h j hj
  change j = i at ji
  change k = i at hk
  simpa [← hk] using (ji ▸ hj : q i)

theorem atomic_singleton {p : I → Prop} (h : Atomic p) {i} (hi : p i) :
    ∀ j, p j ↔ one i j := by
  have sub : Sub (one i) p := fun j eq => (show j = i from eq) ▸ hi
  exact fun j => ⟨h.2 _ sub ⟨i, rfl⟩ j, sub j⟩

structure OrderIso (I : Type u) (J : Type v) where
  f : (I → Prop) → (J → Prop)
  g : (J → Prop) → (I → Prop)
  mono : ∀ {p q}, Sub p q → Sub (f p) (f q)
  revMono : ∀ {p q}, Sub p q → Sub (g p) (g q)
  gf : ∀ p i, g (f p) i ↔ p i
  fg : ∀ q j, f (g q) j ↔ q j

theorem OrderIso.inhabited (E : OrderIso I J) {p : I → Prop} (h : ∃ i, p i) :
    ∃ j, E.f p j := by
  classical
  apply Classical.byContradiction
  intro hn
  have le : Sub (E.f p) (E.f (fun _ => False)) :=
    fun j hj => False.elim (hn ⟨j, hj⟩)
  obtain ⟨i, hi⟩ := h
  exact (E.gf _ i).mp (E.revMono le i ((E.gf p i).mpr hi))

def OrderIso.symm (E : OrderIso I J) : OrderIso J I :=
  ⟨E.g, E.f, E.revMono, E.mono, E.fg, E.gf⟩

theorem OrderIso.map_atomic (E : OrderIso I J) {p} (h : Atomic p) : Atomic (E.f p) := by
  refine ⟨E.inhabited h.1, ?_⟩
  intro q below pos
  have pre : Sub (E.g q) p := fun i hi => (E.gf _ i).mp (E.revMono below i hi)
  have rev := h.2 (E.g q) pre (E.symm.inhabited pos)
  exact fun j hj => (E.fg q j).mp (E.mono rev j hj)

theorem OrderIso.atom_index_injection (E : OrderIso I J) :
    ∃ f : I → J, ∀ a b, f a = f b → a = b := by
  classical
  let h := fun i => E.map_atomic (one_atomic i)
  let f := fun i => Classical.choose (h i).1
  have hf : ∀ i, E.f (one i) (f i) := fun i => Classical.choose_spec (h i).1
  refine ⟨f, ?_⟩
  intro a b eq
  have le : Sub (E.f (one a)) (E.f (one b)) := by
    intro j hj
    have pj := ((atomic_singleton (h a) (hf a)) j).mp hj
    exact ((atomic_singleton (h b) (hf b)) j).mpr ((show j = f a from pj).trans eq)
  exact (E.gf (one b) a).mp (E.revMono le a ((E.gf (one a) a).mpr rfl))

end Powerset

end MSFS.RestrictedMinima
