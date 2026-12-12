import InternalGauges

/-! Reconstruction on the ordinary split discrete-fibration presentation.
A terminal element is supplied with its unique incoming arrows. Maps are
*all* natural transformations. No comparison functor or site equivalence
is an input. -/
namespace MSFS.PrincipalRebuild
open BoundedStageSites MarkedSiteLifting InternalGauges ExternalGauges
universe u v i j

structure Family (D : Category.{u,v}) where
  val : D.Obj → Type v
  res : {a b : D.Obj} → D.Hom a b → val b → val a
  identity : ∀ {a} (x : val a), res (D.id a) x = x
  composite : ∀ {a b c} (f : D.Hom a b) (g : D.Hom b c) (x : val c),
    res (D.comp f g) x = res f (res g x)

structure Pointed (D : Category) extends Family D where
  apex : D.Obj
  top : val apex
  toTop : {a : D.Obj} → val a → D.Hom a apex
  liesOver : ∀ {a} (x : val a), res (toTop x) top = x
  unique : ∀ {a} (x : val a) (f : D.Hom a apex), res f top = x → f = toTop x

variable {D : Category.{u,v}} {X Y Z : Pointed D}

structure Morph (X Y : Pointed D) where
  app : ∀ {a}, X.val a → Y.val a
  natural : ∀ {a b} (f : D.Hom a b) (x : X.val b),
    app (X.res f x) = Y.res f (app x)

theorem ext {m n : Morph X Y} (h : ∀ {a} (x : X.val a), m.app x = n.app x) : m = n := by
  cases m with
  | mk f p =>
    cases n with
    | mk g q =>
      have : @f = @g := by funext a x; exact h x
      cases this
      rfl

abbrev stage (D : Category) : Category where
  Obj := Pointed D
  Hom := Morph
  id _ := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), by intros; rw [f.natural, g.natural]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem over {a b} (f : D.Hom a b) (x : X.val b) :
    X.toTop (X.res f x) = D.comp f (X.toTop x) :=
  (X.unique _ _ (by rw [X.composite, X.liesOver])).symm

def encode (X Y : Pointed D) (f : D.Hom X.apex Y.apex) : Morph X Y where
  app x := Y.res (D.comp (X.toTop x) f) Y.top
  natural g x := by rw [over, D.assoc, Y.composite]

def decode (m : Morph X Y) : D.Hom X.apex Y.apex := Y.toTop (m.app X.top)

theorem decode_encode (f : D.Hom X.apex Y.apex) : decode (encode X Y f) = f := by
  have t := X.unique X.top (D.id _) (X.identity _)
  unfold decode encode
  change Y.toTop (Y.res (D.comp (X.toTop X.top) f) Y.top) = f
  rw [← t, D.id_comp]
  exact (Y.unique _ f rfl).symm

theorem encode_decode (m : Morph X Y) : encode X Y (decode m) = m := by
  apply ext
  intro a x
  change Y.res (D.comp (X.toTop x) (Y.toTop (m.app X.top))) Y.top = m.app x
  rw [Y.composite, Y.liesOver, ← m.natural, X.liesOver]

theorem encode_id (X : Pointed D) : encode X X (D.id _) = (stage D).id X := by
  apply ext
  intro a x
  change X.res (D.comp (X.toTop x) (D.id _)) X.top = x
  rw [D.comp_id, X.liesOver]

theorem encode_comp (f : D.Hom X.apex Y.apex) (g : D.Hom Y.apex Z.apex) :
    encode X Z (D.comp f g) = (stage D).comp (encode X Y f) (encode Y Z g) := by
  apply ext
  intro a x
  change Z.res (D.comp (X.toTop x) (D.comp f g)) Z.top =
    Z.res (D.comp (Y.toTop (Y.res (D.comp (X.toTop x) f) Y.top)) g) Z.top
  rw [← Y.unique _ (D.comp (X.toTop x) f) rfl, D.assoc]

abbrev slice (a : D.Obj) : Pointed D where
  val b := D.Hom b a
  res f g := D.comp f g
  identity _ := D.id_comp _
  composite _ _ _ := D.assoc ..
  apex := a
  top := D.id _
  toTop f := f
  liesOver _ := D.comp_id _
  unique _ f h := (D.comp_id f).symm.trans h

abbrev rebuild (D : Category) : Functor D (stage D) where
  obj := slice
  map f := encode _ _ f
  map_id _ := encode_id _
  map_comp {a b c} f g := encode_comp (X := slice a) (Y := slice b) (Z := slice c) f g

def full (D : Category) : FullyFaithful (rebuild D) :=
  ⟨fun m => decode m, fun m => encode_decode m, fun {a b} f => decode_encode (X := slice a) (Y := slice b) f⟩

def representatives (D : Category) : Lifts (Functor.id (stage D)) (rebuild D) where
  obj X := X.apex
  comparison X := ⟨encode _ _ (D.id _), encode _ _ (D.id _),
    by rw [← encode_comp, D.id_comp, encode_id],
    by rw [← encode_comp, D.id_comp, encode_id]⟩

/-- Test a sieve on X by lifting each arrow to its terminal label. -/
def test (S : Sieve (stage D) X) : Sieve D X.apex where
  mem {a} f := S.mem (encode (slice a) X f)
  down {a b} f g h := by
    rw [encode_comp (X := slice b) (Y := slice a) (Z := X)]
    exact S.down _ _ h

theorem test_pull (S : Sieve (stage D) X) (m : Morph Y X) {a} (f : D.Hom a Y.apex) :
    (test (S.pull m)).mem f ↔ ((test S).pull (decode m)).mem f := by
  change S.mem ((stage D).comp (encode (slice a) Y f) m) ↔
    S.mem (encode (slice a) X (D.comp f (decode m)))
  rw [encode_comp (X := slice a) (Y := Y) (Z := X), encode_decode]

def topology (J : Topology D) : Topology (stage D) where
  covers S := J.covers (test S)
  congr S T h := J.congr _ _ (fun _ => h _)
  maximal _ := (J.congr (Sieve.max _ _) _ (fun _ => Iff.rfl)).mp (J.maximal _)
  stable S m h :=
    (J.congr _ _ (fun f => test_pull S m f)).mpr (J.stable _ (decode m) h)
  transitive {X} S T h k := by
    apply J.transitive (test S) (test T) h
    intro a f hf
    have e := (J.congr _ _ (fun g => test_pull T (encode (slice a) X f) g)).mp
      (k (encode (slice a) X f) hf)
    rwa [decode_encode] at e

theorem exact_trace (J : Topology D) : ExactTrace (rebuild D) J (topology J) :=
  fun _ _ => Iff.rfl

variable {M : Marking D} {N : Marking (stage D)}

def comparison (m : Internal M) (n : Internal N) (J : Topology D) :
    Lift M N J (topology J) where
  forward := rebuild D
  homs := full D
  representatives := representatives D
  gauges f := by
    constructor
    · exact fun h => N.iso ((rebuild D).mapIso (m.iso f h))
    · intro h
      have g := M.iso ((full D).liftIso (n.iso _ h))
      change M.marked ((full D).preimage ((rebuild D).map f)) at g
      rwa [FullyFaithful.preimage_map] at g
  covers := exact_trace J

theorem principal_idem4 (m : Internal M) (n : Internal N)
    (J : Topology D) (indices : Category.{i,j} → Prop) :
    ∃ L, Idem4 (@M.marked) (@N.marked) J (topology J) indices L :=
  (internal_iff m n indices).mpr ⟨(comparison m n J).comparison⟩



/-- Object part of a functor of categories of elements with a specified
base isomorphism. The equation for arrows uses the *forced* image of f. -/
structure Weak (X Y : Pointed D) where
  base : ∀ {a}, X.val a → D.Obj
  value : ∀ {a} (x : X.val a), Y.val (base x)
  label : ∀ {a} (x : X.val a), Iso D (base x) a
  arrow : ∀ {a b} (f : D.Hom a b) (x : X.val b),
    value (X.res f x) =
    Y.res (D.comp (label (X.res f x)).hom (D.comp f (label x).inv)) (value x)

def Weak.normalize (m : Weak X Y) : Morph X Y where
  app x := Y.res (m.label x).inv (m.value x)
  natural f x := by
    rw [m.arrow f x, ← Y.composite, Iso.inv_hom_comp, Y.composite]

def strict (m : Morph X Y) : Weak X Y where
  base {a} _ := a
  value x := m.app x
  label _ := ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  arrow f x := by
    change m.app (X.res f x) = Y.res (D.comp (D.id _) (D.comp f (D.id _))) (m.app x)
    rw [D.id_comp, D.comp_id, m.natural]

theorem normalize_strict (m : Morph X Y) : (strict m).normalize = m :=
  ext (fun _ => Y.identity _)

/-- Compatibility of an isomorphism over the given labels. A comparison
has no further choices: the target has discrete fibres. -/
def Compatible (m n : Weak X Y) : Prop :=
  ∀ {a} (x : X.val a),
    Y.res (D.comp (m.label x).hom (n.label x).inv) (n.value x) = m.value x

theorem compatible_iff (m n : Weak X Y) :
    Compatible m n ↔ m.normalize = n.normalize := by
  constructor
  · intro h
    apply ext
    intro a x
    change Y.res (m.label x).inv (m.value x) = Y.res (n.label x).inv (n.value x)
    rw [← h x, ← Y.composite, Iso.inv_hom_comp]
  · intro e a x
    have eq := congrArg (fun (t : Morph X Y) => t.app x) e
    change Y.res (m.label x).inv (m.value x) = Y.res (n.label x).inv (n.value x) at eq
    rw [Y.composite, ← eq, ← Y.composite, Iso.hom_inv, Y.identity]

theorem compatible_iff_arrow (m n : Weak X Y) :
    Compatible m n ↔ decode m.normalize = decode n.normalize := by
  rw [compatible_iff]
  exact ⟨fun h => congrArg decode h, fun h => by
    rw [← encode_decode m.normalize, ← encode_decode n.normalize, h]⟩

theorem realizes (X Y : Pointed D) (f : D.Hom X.apex Y.apex) :
    decode (strict (encode X Y f)).normalize = f := by
  rw [normalize_strict, decode_encode]

/-- Comparison into a terminal-valued reflector is forced on each object. -/
theorem unique_comparison {a} (x : Y.val a) (f g : D.Hom a Y.apex)
    (hf : Y.res f Y.top = x) (hg : Y.res g Y.top = x) : f = g :=
  (Y.unique x f hf).trans (Y.unique x g hg).symm



def Weak.then (m : Weak X Y) (n : Weak Y Z) : Weak X Z where
  base x := n.base (m.value x)
  value x := n.value (m.value x)
  label x := (n.label (m.value x)).trans (m.label x)
  arrow f x := by
    change n.value (m.value (X.res f x)) = Z.res
      (D.comp (D.comp (n.label (m.value (X.res f x))).hom (m.label (X.res f x)).hom)
      (D.comp f (D.comp (m.label x).inv (n.label (m.value x)).inv))) (n.value (m.value x))
    rw [m.arrow f x, n.arrow]
    simp only [D.assoc]

theorem normalize_comp (m : Weak X Y) (n : Weak Y Z) :
    (m.then n).normalize = (stage D).comp m.normalize n.normalize := by
  apply ext
  intro a x
  change Z.res (D.comp (m.label x).inv (n.label (m.value x)).inv) (n.value (m.value x)) =
    n.normalize.app (Y.res (m.label x).inv (m.value x))
  rw [n.normalize.natural, Z.composite]
  rfl

#print axioms principal_idem4
#print axioms compatible_iff_arrow
end MSFS.PrincipalRebuild
