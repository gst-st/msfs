import MarkedSiteLifting

/-! MSFS prop:equal-minima-lift. Two tests that survive matching
reachability, sizes of fibres and hom cardinalities. -/
namespace MSFS.LiftObstructions
open BoundedStageSites MarkedSiteLifting

/-- Two multiplication tables on the same four elements. -/
abbrev Four := Bool × Bool

def klein (x y : Four) : Four := (x.1 ^^ y.1, x.2 ^^ y.2)

def cyclic (x y : Four) : Four :=
  (x.1 ^^ y.1, (x.2 ^^ y.2) ^^ (x.1 && y.1))

abbrev groupSite (mul : Four → Four → Four)
    (left : ∀ a, mul (false,false) a = a)
    (right : ∀ a, mul a (false,false) = a)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) : Category where
  Obj := Unit
  Hom _ _ := Four
  id _ := (false,false)
  comp := mul
  id_comp := left
  comp_id := right
  assoc := assoc

abbrev C4 := groupSite cyclic (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
  (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
  (by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; revert a b c d e f; decide)
abbrev V4 := groupSite klein (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
  (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
  (by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; revert a b c d e f; decide)

theorem all_invertible :
    (∀ a, ∃ b, cyclic a b = (false,false) ∧ cyclic b a = (false,false)) ∧
    (∀ a, klein a a = (false,false)) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(a,a ^^ b), ?_⟩
    revert a b
    decide
  · rintro ⟨a,b⟩
    revert a b
    decide

theorem no_adjoint_equivalence : ¬ Nonempty (AdjointEquivalence C4 V4) := by
  rintro ⟨E⟩
  let f : C4.Hom () () := (true,false)
  have impossible : C4.comp f f = C4.id () := by
    apply (MarkedEquivalence.homBijection E).injective
    rw [E.forward.map_comp, E.forward.map_id]
    exact all_invertible.2 (E.forward.map f)
  exact (by decide : cyclic (true,false) (true,false) ≠ (false,false)) impossible

/-- A one-object bicategory with 1-arrows C₂ and scalar automorphisms
C₂ at each arrow. Tensor and vertical composition of scalars are XOR. -/
def twist (a b c : Bool) := a && b && c

theorem pentagon : ∀ a b c d,
    (twist b c d ^^ twist a (b ^^ c) d ^^ twist a b c) =
    (twist (a ^^ b) c d ^^ twist a b (c ^^ d)) := by decide

theorem normalized : ∀ a b,
    twist false a b = false ∧ twist a false b = false ∧ twist a b false = false := by decide

/-- Even an unnormalized tensorator fails. The coherence equation at
(1,0,1) forces the two cross terms to agree; at (1,1,1) they must differ. -/
def Coboundary (p : Bool → Bool → Bool) : Prop :=
  ∀ a b c, (p b c ^^ p (a ^^ b) c ^^ p a (b ^^ c) ^^ p a b) = twist a b c

theorem no_tensorator : ¬ ∃ p, Coboundary p := by
  rintro ⟨p,h⟩
  have cross := h true false true
  have corner := h true true true
  have inconsistent : ∀ x y z : Bool, (x ^^ z ^^ z ^^ y) = false →
      (z ^^ x ^^ y ^^ z) = true → False := by decide
  exact inconsistent (p false true) (p true false) (p true true) cross corner

/-- A bijective action on a C₂ carrier preserving the identity fixes both
elements. This applies to the 1-arrow group and each automorphism group. -/
theorem fixed (f : Bool → Bool) (inj : Function.Injective f) (zero : f false = false) :
    ∀ x, f x = x := by
  intro x
  cases x with
  | false => exact zero
  | true =>
    cases h : f true with
    | false => exact False.elim (Bool.noConfusion (inj (h.trans zero.symm)))
    | true => rfl

#print axioms no_adjoint_equivalence
#print axioms pentagon
#print axioms no_tensorator
#print axioms fixed
end MSFS.LiftObstructions
