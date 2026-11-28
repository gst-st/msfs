import BoundedStageSites
import RestrictedMinima

/-! MSFS. Effective sections on a dense family of charts, the surviving
quotient of a classifier family, and the obstruction on a rebuilt stage. -/
namespace MSFS.RebuiltPowersetDescent
open BoundedStageSites RestrictedMinima

universe u v w d

variable {C : Category.{u,v}}

/-- Sections and restrictions of an ordinary set-valued presheaf. -/
structure Sections (C : Category.{u,v}) where
  Obj : C.Obj → Type w
  res : {X Y : C.Obj} → C.Hom X Y → Obj Y → Obj X
  res_id : ∀ X x, res (C.id X) x = x
  res_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z) x,
    res (C.comp f g) x = res f (res g x)

variable {I : Type d} {probe : I → C.Obj} {F G : Sections C}

/-- All sections over charts mapping to X, compatible under every map
between charts over X. This uses the full family of refinements. -/
structure Matching (probe : I → C.Obj) (F : Sections C) (X : C.Obj) where
  val : (i : I) → C.Hom (probe i) X → F.Obj (probe i)
  compatible : ∀ i j (k : C.Hom (probe i) (probe j)) (f : C.Hom (probe j) X),
    F.res k (val j f) = val i (C.comp k f)

/-- Chosen reconstruction of sections from compatible dense-chart data
and separatedness. On an ordinary site these are the matching and uniqueness
properties on a full dense basis. No comparison between F and G is assumed. -/
structure Reconstruction (probe : I → C.Obj) (F : Sections C) where
  glue : {X : C.Obj} → Matching probe F X → F.Obj X
  restrict_glue : ∀ {X} (m : Matching probe F X) i f, F.res f (glue m) = m.val i f
  separated : ∀ {X} {x y : F.Obj X},
    (∀ i (f : C.Hom (probe i) X), F.res f x = F.res f y) → x = y

structure ChartMap (probe : I → C.Obj) (F G : Sections C) where
  app : (i : I) → F.Obj (probe i) → G.Obj (probe i)
  natural : ∀ i j (k : C.Hom (probe i) (probe j)) x,
    G.res k (app j x) = app i (F.res k x)

structure SectionMap (F G : Sections C) where
  app : (X : C.Obj) → F.Obj X → G.Obj X
  natural : ∀ {X Y} (f : C.Hom X Y) x, G.res f (app Y x) = app X (F.res f x)

def SectionMap.onCharts (e : SectionMap F G) (probe : I → C.Obj) : ChartMap probe F G :=
  ⟨fun i => e.app (probe i), fun _ _ k x => e.natural k x⟩

def ChartMap.matching (e : ChartMap probe F G) {X} (x : F.Obj X) : Matching probe G X where
  val i f := e.app i (F.res f x)
  compatible i j k f := (e.natural i j k _).trans (congrArg (e.app i) (F.res_comp k f x).symm)

def ChartMap.extend (e : ChartMap probe F G) (g : Reconstruction probe G) : SectionMap F G where
  app _ x := g.glue (e.matching x)
  natural f x := by
    apply g.separated
    intro i k
    rw [← G.res_comp k f, g.restrict_glue, g.restrict_glue]
    exact congrArg (e.app i) (F.res_comp k f x)

theorem ChartMap.extends (e : ChartMap probe F G) (g : Reconstruction probe G)
    (i : I) (x : F.Obj (probe i)) : (e.extend g).app (probe i) x = e.app i x := by
  have h := g.restrict_glue (e.matching x) i (C.id (probe i))
  exact (G.res_id _ _).symm.trans (h.trans (congrArg (e.app i) (F.res_id _ _)))

theorem SectionMap.determined (e e' : SectionMap F G) (g : Reconstruction probe G)
    (h : ∀ i x, e.app (probe i) x = e'.app (probe i) x) (X) (x : F.Obj X) :
    e.app X x = e'.app X x :=
  g.separated (fun i f => (e.natural f x).trans ((h i _).trans (e'.natural f x).symm))

structure ChartIso (probe : I → C.Obj) (F G : Sections C) where
  hom : ChartMap probe F G
  inv : ChartMap probe G F
  left : ∀ i x, inv.app i (hom.app i x) = x
  right : ∀ i x, hom.app i (inv.app i x) = x

structure SectionIso (F G : Sections C) where
  hom : SectionMap F G
  inv : SectionMap G F
  left : ∀ X x, inv.app X (hom.app X x) = x
  right : ∀ X x, hom.app X (inv.app X x) = x

private theorem extend_inverse (a : ChartMap probe F G) (b : ChartMap probe G F)
    (f : Reconstruction probe F) (g : Reconstruction probe G)
    (h : ∀ i x, b.app i (a.app i x) = x) (X) (x : F.Obj X) :
    (b.extend f).app X ((a.extend g).app X x) = x := by
  apply f.separated
  intro i k
  rw [(b.extend f).natural, (a.extend g).natural, b.extends, a.extends, h]

theorem iso_iff_dense_charts (f : Reconstruction probe F) (g : Reconstruction probe G) :
    Nonempty (SectionIso F G) ↔ Nonempty (ChartIso probe F G) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.onCharts probe, e.inv.onCharts probe,
      fun i => e.left (probe i), fun i => e.right (probe i)⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.extend g, e.inv.extend f,
      extend_inverse _ _ f g e.left, extend_inverse _ _ g f e.right⟩⟩

/-- Each nonempty sieve at a minimal probe is maximal if endomorphisms
at the probe are invertible: minimality yields a return arrow, and the
endomorphism corrects it to a section of the given arrow. -/
theorem nonempty_sieve_maximal {P : C.Obj}
    (minimal : ∀ {T}, C.Hom T P → Nonempty (C.Hom P T))
    (endo : ∀ e : C.Hom P P, ∃ i : C.Hom P P, C.comp i e = C.id P)
    (S : Sieve C P) (inhabited : ∃ T, ∃ f : C.Hom T P, S.mem f)
    {X} (h : C.Hom X P) : S.mem h := by
  obtain ⟨T, f, hf⟩ := inhabited
  obtain ⟨s⟩ := minimal f
  obtain ⟨i, hi⟩ := endo (C.comp s f)
  have identity : S.mem (C.id P) := hi ▸ S.down _ i (S.down f s hf)
  have every := S.down (C.id P) h identity
  simpa only [C.comp_id] using every

variable {Idx : Type u} {Labels : Type v} {First : Type w}

/-- Kernel of the map sending an old family member to its completed
object-equivalence class; its quotient counts each surviving label once. -/
def gluedKernel (label : Idx → Labels) : Setoid Idx :=
  ⟨fun i j => label i = label j, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

abbrev Surviving (label : Idx → Labels) := Quotient (gluedKernel label)

def survivingLabel (label : Idx → Labels) : Surviving label → Labels :=
  Quotient.lift label (fun _ _ h => h)

theorem survivingLabel_injective (label : Idx → Labels) : Function.Injective (survivingLabel label) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ i =>
    induction y using Quotient.inductionOn with
    | _ j => exact fun eq => Quotient.sound eq

/-- This counts the quotient even when some of the old pairs coalesce.
A smaller label set accommodates the surviving family iff it supplies
codes whose equality kernel is exactly the completed equality kernel. -/
theorem surviving_embeds_iff_code (label : Idx → Labels) :
    (∃ f : Surviving label → First, Function.Injective f) ↔
    ∃ code : Idx → First, ∀ i j, code i = code j ↔ label i = label j := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f (Quotient.mk _ i), fun i j =>
      ⟨fun h => congrArg (survivingLabel label) (hf h), fun h => congrArg f (Quotient.sound h)⟩⟩
  · rintro ⟨code, hc⟩
    refine ⟨Quotient.lift code (fun i j h => (hc i j).mpr h), ?_⟩
    intro x y
    induction x using Quotient.inductionOn with
    | _ i =>
      induction y using Quotient.inductionOn with
      | _ j => exact fun h => Quotient.sound ((hc i j).mp h)

/-- The rebuilt stage carries a probe for each completed base label.
Failure to encode the surviving powerset family into the first minima
already rules out a comparison, including when there are further labels. -/
theorem no_rebuilt_comparison_of_no_code {X Y} {S : Stage X First} {T : Stage Y Labels}
    (label : Idx → Labels)
    (noCode : ¬ ∃ code : Idx → First, ∀ i j, code i = code j ↔ label i = label j) :
    ¬ Nonempty (Comparison S T) := by
  rintro ⟨E⟩
  apply noCode
  exact (surviving_embeds_iff_code label).mp
    ⟨fun z => E.symm.onLabels (survivingLabel label z),
     fun _ _ h => survivingLabel_injective label (E.symm.labels_injective h)⟩

/-! A pointwise bijection need not respect chart symmetries. On the one-object
groupoid of the cyclic group of order two, the two sections below have the
same underlying two-element set. One action is trivial and the other swaps
the elements. This checks why all refinement arrows belong in the test. -/
namespace Monodromy

def site : Category where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp f g := Bool.xor f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def trivialSections : Sections site where
  Obj _ := Bool
  res _ x := x
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

def regularSections : Sections site where
  Obj _ := Bool
  res k x := Bool.xor k x
  res_id _ x := by cases x <;> rfl
  res_comp f g x := by cases f <;> cases g <;> cases x <;> rfl

theorem pointwise_equal (X : site.Obj) : trivialSections.Obj X = regularSections.Obj X := rfl

theorem no_natural_map : ¬ Nonempty (SectionMap trivialSections regularSections) := by
  rintro ⟨f⟩
  have h := f.natural (X := ()) (Y := ()) true false
  change Bool.xor true (f.app () false) = f.app () false at h
  exact (fun (b : Bool) => (by cases b <;> decide : Bool.xor true b ≠ b)) _ h

theorem no_section_iso : ¬ Nonempty (SectionIso trivialSections regularSections) :=
  fun ⟨e⟩ => no_natural_map ⟨e.hom⟩

end Monodromy

#print axioms Monodromy.no_section_iso
#print axioms iso_iff_dense_charts
#print axioms nonempty_sieve_maximal
#print axioms surviving_embeds_iff_code
#print axioms no_rebuilt_comparison_of_no_code
end MSFS.RebuiltPowersetDescent
