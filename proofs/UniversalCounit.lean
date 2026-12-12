import SiteColimits

/-! MSFS: universal arrows for the ordinary external-gauge case of Idem-4.
There is no assumption of internal invertibility. The arrow into each
target is given, but neither a functorial right action nor a unit is part
of the input. Composition 'C.comp f g' means g after f. -/
namespace MSFS.UniversalCounit
open BoundedStageSites SiteColimits

universe u v w z i j
variable {A : Category.{u,v}} {B : Category.{w,z}} {I : Category.{i,j}}
variable {L : Functor A B}

/-- The chosen inverse to the hom bijection, with both equations. -/
structure Universal (L : Functor A B) where
  obj : B.Obj → A.Obj
  eps : ∀ y, B.Hom (L.obj (obj y)) y
  transpose : ∀ {x y}, B.Hom (L.obj x) y → A.Hom x (obj y)
  factor : ∀ {x y} (f : B.Hom (L.obj x) y), B.comp (L.map (transpose f)) (eps y) = f
  unique : ∀ {x y} (g : A.Hom x (obj y)), transpose (B.comp (L.map g) (eps y)) = g

/-- Adjunction by natural unit, natural counit and triangle identities. -/
structure Adjunction (L : Functor A B) where
  right : Functor B A
  unit : ∀ x, A.Hom x (right.obj (L.obj x))
  counit : ∀ y, B.Hom (L.obj (right.obj y)) y
  natural_unit : ∀ {x x'} (f : A.Hom x x'),
    A.comp f (unit x') = A.comp (unit x) (right.map (L.map f))
  natural_counit : ∀ {y y'} (g : B.Hom y y'),
    B.comp (L.map (right.map g)) (counit y') = B.comp (counit y) g
  triangle_left : ∀ x, B.comp (L.map (unit x)) (counit (L.obj x)) = B.id (L.obj x)
  triangle_right : ∀ y, A.comp (unit (right.obj y)) (right.map (counit y)) = A.id (right.obj y)

namespace Universal
variable (U : Universal L)

theorem ext {x y} {f g : A.Hom x (U.obj y)}
    (h : B.comp (L.map f) (U.eps y) = B.comp (L.map g) (U.eps y)) : f = g :=
  (U.unique f).symm.trans ((congrArg U.transpose h).trans (U.unique g))

def action {y y'} (g : B.Hom y y') := U.transpose (B.comp (U.eps y) g)

theorem natural_eps {y y'} (g : B.Hom y y') :
    B.comp (L.map (U.action g)) (U.eps y') = B.comp (U.eps y) g :=
  U.factor _

abbrev right : Functor B A where
  obj := U.obj
  map := U.action
  map_id y := by
    apply U.ext
    rw [U.natural_eps, L.map_id, B.id_comp, B.comp_id]
  map_comp f g := by
    apply U.ext
    rw [U.natural_eps, L.map_comp, B.assoc, U.natural_eps, ← B.assoc (L.map (U.action f)), U.natural_eps, B.assoc]

def eta (x : A.Obj) := U.transpose (B.id (L.obj x))

theorem triangle (x : A.Obj) :
    B.comp (L.map (U.eta x)) (U.eps (L.obj x)) = B.id (L.obj x) :=
  U.factor _

def adjunction : Adjunction L where
  right := U.right
  unit := U.eta
  counit := U.eps
  natural_counit := U.natural_eps
  triangle_left := U.triangle
  natural_unit := by
    intro x x' f
    apply U.ext
    change B.comp (L.map (A.comp f (U.eta x'))) (U.eps (L.obj x')) =
      B.comp (L.map (A.comp (U.eta x) (U.action (L.map f)))) (U.eps (L.obj x'))
    rw [L.map_comp, B.assoc, U.triangle, B.comp_id, L.map_comp, B.assoc, U.natural_eps,
      ← B.assoc, U.triangle, B.id_comp]
  triangle_right := by
    intro y
    apply U.ext
    change B.comp (L.map (A.comp (U.eta (U.obj y)) (U.action (U.eps y)))) (U.eps y) =
      B.comp (L.map (A.id (U.obj y))) (U.eps y)
    rw [L.map_id, B.id_comp, L.map_comp, B.assoc, U.natural_eps, ← B.assoc, U.triangle,
      B.id_comp]

theorem precompose {x x' y} (f : A.Hom x x') (h : B.Hom (L.obj x') y) :
    U.transpose (B.comp (L.map f) h) = A.comp f (U.transpose h) := by
  apply U.ext
  rw [U.factor, L.map_comp, B.assoc, U.factor]

/-- Every cocone over the image diagram pulls back by transposing its
legs. Naturality in the index follows from uniqueness of factorization. -/
abbrev pull {D : Functor I A} (t : Cocone (D.then L)) : Cocone D where
  vertex := U.obj t.vertex
  leg i := U.transpose (t.leg i)
  commutes k := by
    rw [← U.precompose]
    exact congrArg U.transpose (t.commutes k)

include U in
/-- All colimits that already exist in the source are preserved. -/
theorem preserves_colimits {D : Functor I A} (s : Cocone D) (hs : IsColimit s) :
    IsColimit (s.map L) := by
  intro t
  obtain ⟨f, fact, unique⟩ := hs (U.pull t)
  refine ⟨B.comp (L.map f) (U.eps t.vertex), ?_, ?_⟩
  · intro i
    change B.comp (L.map (s.leg i)) _ = _
    rw [← B.assoc, ← L.map_comp, fact]
    exact U.factor _
  · intro g hg
    have e : U.transpose g = f := by
      apply unique
      intro i
      rw [← U.precompose]
      exact congrArg U.transpose (hg i)
    rw [← e, U.factor]

end Universal

/-- Conversely the adjunction recovers the specified hom bijection,
with the original counit as the universal arrow. -/
def Adjunction.universal (E : Adjunction L) : Universal L where
  obj := E.right.obj
  eps := E.counit
  transpose {x y} g := A.comp (E.unit x) (E.right.map g)
  factor := by
    intro x y g
    rw [L.map_comp, B.assoc, E.natural_counit, ← B.assoc, E.triangle_left, B.id_comp]
  unique := by
    intro x y f
    rw [E.right.map_comp, ← A.assoc, ← E.natural_unit, A.assoc, E.triangle_right, A.comp_id]

theorem adjunction_iff_universal : Nonempty (Adjunction L) ↔ Nonempty (Universal L) :=
  ⟨fun ⟨e⟩ => ⟨e.universal⟩, fun ⟨u⟩ => ⟨u.adjunction⟩⟩

#print axioms adjunction_iff_universal
#print axioms Universal.preserves_colimits
end MSFS.UniversalCounit
