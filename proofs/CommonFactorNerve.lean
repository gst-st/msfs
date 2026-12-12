import BoundedStageSites
import RestrictedMinima

/-! MSFS prop:common-factor-nerve. A common upper bound for point probes
forces one base arrow factoring through every label, up to isomorphism.
Conversely an explicit bounded diamond realizes all the factors at once.
The paper verifies presentability of the diamond and admissibility of
its identity reflector. -/
namespace MSFS.CommonFactorNerve
open BoundedStageSites RestrictedMinima

universe u v w a b
variable {B : Category.{u,v}} {I : Type w}

/-- One fixed composite for every factor. -/
structure Factor (d : I → B.Obj) where
  src : B.Obj
  dst : B.Obj
  diagonal : B.Hom src dst
  into : ∀ i, B.Hom src (d i)
  out : ∀ i, B.Hom (d i) dst
  same : ∀ i, B.comp (into i) (out i) = diagonal

structure Bounds (C : Category) {I : Type w} (x : I → C.Obj) where
  bot : C.Obj
  -- It suffices to bound the selected objects, so the common target may come from a coproduct.
  top : C.Obj
  first : ∀ x, C.Hom bot x
  last : ∀ i, C.Hom (x i) top
  initial : ∀ x (f : C.Hom bot x), f = first x

def extract {C : Category.{a,b}} (x : I → C.Obj) (bounds : Bounds C x) (F : Functor C B)
    {d : I → B.Obj} (e : ∀ i, Iso B (F.obj (x i)) (d i)) : Factor d where
  src := F.obj bounds.bot
  dst := F.obj bounds.top
  diagonal := F.map (bounds.first bounds.top)
  into i := B.comp (F.map (bounds.first (x i))) (e i).hom
  out i := B.comp (e i).inv (F.map (bounds.last i))
  same i := by
    rw [B.assoc, Iso.hom_inv_comp, ← F.map_comp]
    exact congrArg F.map (bounds.initial _ _)

inductive Vertex (I : Type w)
  | bot | atom (i : I) | top

open Vertex
inductive Arrow : Vertex I → Vertex I → Type w
  | refl (a) : Arrow a a
  | enter (i) : Arrow bot (atom i)
  | exitAt (i) : Arrow (atom i) top
  | diag : Arrow bot top

open Arrow
def chain {x y z : Vertex I} : Arrow x y → Arrow y z → Arrow x z
  | .refl _, g => g
  | .enter i, .refl _ => .enter i
  | .enter _, .exitAt _ => .diag
  | .exitAt i, .refl _ => .exitAt i
  | .diag, .refl _ => .diag

def diamond (I : Type w) : Category.{w,w} where
  Obj := Vertex I
  Hom := Arrow
  id := Arrow.refl
  comp := chain
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

theorem thin {x y : Vertex I} (f g : Arrow x y) : f = g := by cases f <;> cases g <;> rfl

def bounds (I : Type w) : Bounds (diamond I) (@Vertex.atom I) where
  bot := Vertex.bot
  top := Vertex.top
  first := fun (x : Vertex I) => match x with
    | bot => .refl _
    | atom i => .enter i
    | top => .diag
  last i := Arrow.exitAt i
  initial _ _ := thin _ _


variable {d : I → B.Obj}
def Factor.obj (q : Factor d) : Vertex I → B.Obj
  | bot => q.src
  | atom i => d i
  | top => q.dst

def Factor.map (q : Factor d) {x y : Vertex I} : Arrow x y → B.Hom (q.obj x) (q.obj y)
  | .refl x => B.id (q.obj x)
  | .enter i => q.into i
  | .exitAt i => q.out i
  | .diag => q.diagonal

def Factor.realize (q : Factor d) : Functor (diamond I) B where
  obj := q.obj
  map := q.map
  map_id _ := rfl
  map_comp f g := by
    change Arrow _ _ at f g
    cases f <;> cases g <;> first | exact (B.id_comp _).symm | exact (B.comp_id _).symm | exact (q.same _).symm

/-- Only the image of the middle objects is prescribed. Both ends and
all comparison arrows must be supplied by the realizing diagram. -/
theorem factor_iff_diamond (d : I → B.Obj) :
    Nonempty (Factor d) ↔
      ∃ F : Functor (diamond I) B, Nonempty (∀ i, Iso B (F.obj (atom i)) (d i)) := by
  constructor
  · rintro ⟨q⟩
    exact ⟨q.realize, ⟨fun i => ⟨B.id (d i), B.id (d i), B.id_comp _, B.id_comp _⟩⟩⟩
  · rintro ⟨F, ⟨h⟩⟩
    exact ⟨extract atom (bounds I) F h⟩

/-- The order criterion is genuinely many-way: every index must use
the same upper object. Transport works even when labels are permuted. -/
theorem joint_iff {X : Type a} {Y : Type b} {L : Type u} {M : Type v} {S : Stage X L} {T : Stage Y M}
    (E : Comparison S T) (labels : I → L) :
    (∃ x, ∀ i, S.reach (S.point (labels i)) x) ↔
      ∃ y, ∀ i, T.reach (T.point (E.onLabels (labels i))) y := by
  constructor
  · rintro ⟨x, hit⟩
    exact ⟨E.send x, fun i => T.trans (E.represents _).2 (E.sends (hit i))⟩
  · rintro ⟨y, hit⟩
    exact ⟨E.back y, fun i =>
      S.trans (E.unit _).1 (E.backs (T.trans (E.represents _).1 (hit i)))⟩


/-! Realizing a hypergraph on a specified subset of the minima. The
auxiliary objects are a top and one bottom object for each allowed face.
Only inclusion in some face matters, so the resulting complex is downward closed. -/
namespace Incidence
inductive Node (V : Type u) (H : Type v)
  | base (h : H) | vertex (v : V) | cap
open Node
variable {V : Type u} {H : Type v} (member : H → V → Prop)

def below : Node V H → Node V H → Prop
  | _, cap => True
  | base h, base k => h = k
  | base h, vertex v => member h v
  | vertex v, vertex w => v = w
  | _, _ => False

theorem reflexive (x : Node V H) : below member x x := by
  cases x <;> first | exact True.intro | rfl

theorem transitive (x y z : Node V H) : below member x y → below member y z → below member x z := by
  cases x <;> cases y <;> cases z <;> simp only [below] <;> intros <;> first | exact True.intro | contradiction | subst_vars; assumption | subst_vars; rfl

def site : Category where
  Obj := Node V H
  Hom x y := PLift (below member x y)
  id x := ⟨reflexive member x⟩
  comp f g := ⟨transitive member _ _ _ f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-- A face containing the entire family is necessary and sufficient.
Singletons are required; nonempty families exclude the empty-index convention. -/
theorem realizes (singletons : ∀ v, ∃ h, member h v) (d : I → V) (i₀ : I) :
    Nonempty (Factor (B := site member) (fun i => vertex (d i))) ↔
      ∃ h, ∀ i, member h (d i) := by
  constructor
  · rintro ⟨q⟩
    have common : ∃ t : Node V H, ∀ i, below member t (vertex (d i)) :=
      ⟨q.src, fun i => (q.into i).down⟩
    obtain ⟨t, h⟩ := common
    cases t with
    | base f => exact ⟨f, h⟩
    | vertex a =>
      obtain ⟨k, hk⟩ := singletons a
      exact ⟨k, fun i => (show a = d i from h i) ▸ hk⟩
    | cap => exact False.elim (h i₀)
  · rintro ⟨h, mem⟩
    exact ⟨⟨base h, cap, ⟨True.intro⟩, fun i => ⟨mem i⟩,
      fun _ => ⟨True.intro⟩, fun _ => rfl⟩⟩

/-- Three edges of a triangle, indexed by the vertex omitted from each edge. -/
def edge (h v : Fin 3) := h ≠ v
theorem pairwise : ∀ a b : Fin 3, ∃ h, edge h a ∧ edge h b := by unfold edge; decide
theorem no_triangle :
    ¬ Nonempty (Factor (B := site edge) (fun i : Fin 3 => vertex i)) := by
  intro q
  have singles (a : Fin 3) : ∃ h, edge h a := by
    obtain ⟨h,e,_⟩ := pairwise a a
    exact ⟨h,e⟩
  obtain ⟨h, avoids⟩ := (realizes edge singles id 0).mp q
  exact avoids h rfl

end Incidence

#print axioms Incidence.realizes
#print axioms Incidence.no_triangle

#print axioms extract
#print axioms Factor.realize
#print axioms factor_iff_diamond
#print axioms joint_iff
end MSFS.CommonFactorNerve
