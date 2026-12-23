/-
Bordisms of dimension 0|1 over a manifold and the sections of the twists on them.
-/
import Canon.Lemmas.Supergeometry.LineCharts
import Canon.Lemmas.Supergeometry.OddIsometries
import Canon.Lemmas.Supergeometry.SheafMaps
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bordisms of dimension `0|1`

In dimension `0|1` the bordism category has the empty manifold as its only object, and a bordism
over a supermanifold `S` is a family over `S` of closed `0|1`-dimensional Euclidean supermanifolds,
mapped to the target manifold.  The monoidal product is the disjoint union.  The twist `T^n` has on
each family a line, whose sections are given by their coefficients in the frames of the family.

## Main definitions

* `Supermanifold.OddFamily.TwistSection`: the sections of the lines of the twists.
* `Supermanifold.EuclideanBordism`: the bordisms over a supermanifold, with their morphisms
  over maps of supermanifolds.
-/

open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [IsManifold I ∞ X] [IsManifold J ∞ Y]
  {M N S S' T T' : Supermanifold.{u}} {U V : Opens S.space} {k : ℕ}

namespace OddFamily

/-- A frame of the family `Y` over a supermanifold `T` that is mapped to `S`: isometries from `k`
copies of `T × ℝ^{0|1}` to `Y`, over the map, that are jointly bijective on the fibres.  They
identify the family that is pulled back to `T` with the disjoint union of the copies. -/
def Frame (Y : OddFamily S) (T : Supermanifold.{u}) (k : ℕ) : Type u :=
  {φ : (f : Hom T S) × (Fin k → Isometry f (line T) Y) //
    ∀ t y, Y.proj.toContinuousMap y = φ.1.toContinuousMap t →
      ∃! i, (φ.2 i).map.toContinuousMap t = y}

/-- The map of the parameters. -/
abbrev Frame.base {Y : OddFamily S} {k : ℕ} (φ : Y.Frame T k) : Hom T S :=
  φ.1.1

/-- The isometries. -/
abbrev Frame.map {Y : OddFamily S} {k : ℕ} (φ : Y.Frame T k) :
    Fin k → Isometry φ.base (line T) Y :=
  φ.1.2

/-- The frame lies over the open set `U`. -/
abbrev Frame.IsOver {Y : OddFamily S} {k : ℕ} (φ : Y.Frame T k) (U : Opens S.space) : Prop :=
  ⊤ ≤ Opens.comap φ.base.toContinuousMap U

/-- The isometry `h` sends the member of the frame `φ'` with the number `i` to that of `φ` with the
number `σ i`. -/
def Frame.IsImage {f : Hom S' S} {Y' : OddFamily S'} {Y : OddFamily S} {k k' : ℕ}
    (φ' : Y'.Frame T k') (h : Isometry f Y' Y) (σ : Fin k' → Fin k) (φ : Y.Frame T k) : Prop :=
  φ.base = f.comp φ'.base ∧ ∀ i, (φ.map (σ i)).map = h.map.comp (φ'.map i).map

/-- The factor `ε` of an isometry `θ ↦ ε θ + η` of odd lines. -/
def Isometry.sign {f : Hom T' T} (e : Isometry f (line T') (line T)) : T'.functions ⊤ :=
  ThetaPair.coeff (e.map.onGlobal (oddTheta ⊤))

/-- The multiplier in the twist `T^n` of the isometry between disjoint unions of `k` odd lines that
applies `e i` to the line with the number `i` and sends it to that with the number `σ i`.  The twist
`T^1` has an odd line for each component, on which an isometry `θ ↦ ε θ + η` acts by `ε`; their
product is the line of the union, so a permutation of the components acts by its sign. -/
def multiplier (n : ℤ) {f : Hom T' T} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (e : Fin k → Isometry f (line T') (line T)) : T'.functions ⊤ :=
  (((Equiv.Perm.sign σ : ℤ) : T'.functions ⊤) * (List.ofFn fun i => (e i).sign).prod) ^ n.natAbs

/-- A section over the open set `U` of the line of the twist `T^n` on the family `Y` of closed
`0|1`-dimensional Euclidean supermanifolds.  It is given by its coefficients in the frames of `Y`
over `U`, which the change of the frame multiplies by the multiplier of the twist.  This is the line
of the source: the tensor power, with the exponent `|n|`, of the top exterior power of the harmonic
spinors on `Y` for positive `n` and of its dual for negative `n`, by
`RefinedNotions.exists_equiv_tensorPower` and `RefinedNotions.exists_equiv_topForms`.

The source builds the lines from harmonic spinors, and the two agree: over manifolds without odd
coordinates the line of `T^1` is the top exterior power of the harmonic spinors and that of `T^{-1}`
is its dual, by `HarmonicSpinor.exists_basis_and_bijective`, and `T^{m+n}` is the tensor product of
`T^m` and `T^n`, by `TwistSection.bijective_lift_timesMap`.

See more: stolz-teichner-supersymmetric-field-theories p.55
See more: stolz-teichner-supersymmetric-field-theories p.56
Convention: the case `d|δ = 0|1`; the lines of `T^n` and of its dual have the same multipliers, which are their own inverses, so the sections of both are the same.  Stated for every family; infinite fibres have no frames, so nothing is asked over them. -/
structure TwistSection (n : ℤ) (Y : OddFamily S) (U : Opens S.space := ⊤) where
  /-- The coefficient in a frame. -/
  coeff : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (_ : φ.IsOver U := by exact le_rfl),
    T.functions ⊤
  coeff_change : ∀ {T T' : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (φ' : Y.Frame T' k)
    (f : Hom T' T) (σ : Equiv.Perm (Fin k)) (e : Fin k → Isometry f (line T') (line T))
    (_ : φ'.base = φ.base.comp f) (_ : ∀ i, (φ'.map i).map = (φ.map (σ i)).map.comp (e i).map)
    (h : φ.IsOver U := by exact le_rfl) (h' : φ'.IsOver U := by exact le_rfl),
      coeff φ' h' = multiplier n σ e * f.onGlobal (coeff φ h)

@[ext]
theorem TwistSection.ext {n : ℤ} {Y : OddFamily S} {s s' : Y.TwistSection n U}
    (h : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (h : φ.IsOver U),
      s.coeff φ h = s'.coeff φ h) : s = s' := by
  obtain ⟨c, _⟩ := s
  obtain ⟨c', _⟩ := s'
  obtain rfl : @c = @c' := funext fun T => funext fun k => funext fun φ => funext fun h' => h φ h'
  rfl

theorem sign_lineIsometry (f : Hom T' T) (g : SuperCommAlgebra.OddIsometry (T'.functions ⊤)) :
    (lineIsometry f g).sign = g.sign :=
  congrArg ThetaPair.coeff (oddLineMap_onGlobal f g)

theorem Isometry.commute_sign {f : Hom T' T} (e : Isometry f (line T') (line T))
    (a : T'.functions ⊤) : Commute e.sign a := by
  obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
  exact (sign_lineIsometry f g).symm ▸ (T'.functions ⊤).even_comm _ a g.parity_sign

theorem Isometry.parity_sign {f : Hom T' T} (e : Isometry f (line T') (line T)) :
    (T'.functions ⊤).parity e.sign = e.sign := by
  obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
  rw [sign_lineIsometry, g.parity_sign]

theorem commute_multiplier (n : ℤ) {f : Hom T' T} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (e : Fin k → Isometry f (line T') (line T)) (a : T'.functions ⊤) :
    Commute (multiplier n σ e) a :=
  ((Int.cast_commute _ _).mul_left (.list_prod_left _ _ fun b hb => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact (e i).commute_sign a)).pow_left _

theorem parity_multiplier (n : ℤ) {f : Hom T' T} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (e : Fin k → Isometry f (line T') (line T)) :
    (T'.functions ⊤).parity (multiplier n σ e) = multiplier n σ e := by
  rw [multiplier, map_pow, map_mul, map_intCast, map_list_prod, List.map_ofFn]
  exact congrArg (fun l : Fin k → T'.functions ⊤ => (_ * (List.ofFn l).prod) ^ n.natAbs)
    (funext fun i => (e i).parity_sign)

namespace TwistSection

variable {n : ℤ} {Y : OddFamily S}

instance : Zero (Y.TwistSection n U) :=
  ⟨fun _ _ => 0, fun _ _ f _ _ _ _ _ _ =>
    (mul_zero _).symm.trans (congrArg _ (map_zero f.onGlobal.toAlgHom).symm)⟩

instance : Add (Y.TwistSection n U) :=
  ⟨fun s t => ⟨fun φ h => s.coeff φ h + t.coeff φ h, fun φ φ' f σ e hb he h h' => by
    rw [s.coeff_change φ φ' f σ e hb he h h', t.coeff_change φ φ' f σ e hb he h h', ← mul_add]
    exact congrArg _ (map_add f.onGlobal.toAlgHom _ _).symm⟩⟩

instance : Neg (Y.TwistSection n U) :=
  ⟨fun s => ⟨fun φ h => -s.coeff φ h, fun φ φ' f σ e hb he h h' => by
    rw [s.coeff_change φ φ' f σ e hb he h h', ← mul_neg]
    exact congrArg _ (map_neg f.onGlobal.toAlgHom _).symm⟩⟩

instance : AddCommGroup (Y.TwistSection n U) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem pullTo_eq {φ : Y.Frame T k} {φ' : Y.Frame T' k} {f : Hom T' T}
    (hb : φ'.base = φ.base.comp f) (h : φ.IsOver U) (h' : φ'.IsOver U) (a : S.functions U) :
    φ'.base.pullTo h' a = f.onGlobal (φ.base.pullTo h a) :=
  congrArg (fun r : SuperCommAlgebra.Hom _ _ => r a) ((Hom.pullTo_congr hb _ _).trans
    (Hom.pullTo_comp_pullTo φ.base f h (map_top _).ge).symm)

/-- The sections of the twist over `U` form a module over the functions on `U`. -/
instance : Module (S.functions U) (Y.TwistSection n U) where
  smul a s := ⟨fun φ h => φ.base.pullTo h a * s.coeff φ h, fun φ φ' f σ e hb he h h' => by
    rw [s.coeff_change φ φ' f σ e hb he h h', pullTo_eq hb h,
      (commute_multiplier _ σ e _).symm.left_comm]
    exact congrArg _ (map_mul f.onGlobal.toAlgHom _ _).symm⟩
  one_smul _ := ext fun φ h =>
    (congrArg (· * _) (map_one (φ.base.pullTo h).toAlgHom)).trans (one_mul _)
  mul_smul a b _ := ext fun φ h =>
    (congrArg (· * _) (map_mul (φ.base.pullTo h).toAlgHom a b)).trans (mul_assoc _ _ _)
  smul_zero _ := ext fun _ _ => mul_zero _
  smul_add _ _ _ := ext fun _ _ => mul_add _ _ _
  add_smul a b _ := ext fun φ h =>
    (congrArg (· * _) (map_add (φ.base.pullTo h).toAlgHom a b)).trans (add_mul _ _ _)
  zero_smul _ := ext fun φ h =>
    (congrArg (· * _) (map_zero (φ.base.pullTo h).toAlgHom)).trans (zero_mul _)

/-- The grading involution: the line of `T^n` on a family with `k` components has the parity of
`n k`. -/
def parity (s : Y.TwistSection n U) : Y.TwistSection n U where
  coeff {T k} φ h := (-1) ^ (n.natAbs * k) * (T.functions ⊤).parity (s.coeff φ h)
  coeff_change φ φ' f σ e hb he h h' := by
    rw [s.coeff_change φ φ' f σ e hb he h h', map_mul, parity_multiplier,
      ((Commute.neg_one_left _).pow_left _).left_comm, ← f.onGlobal.map_parity]
    refine congrArg (_ * ·) (Eq.trans ?_ (map_mul f.onGlobal.toAlgHom _ _).symm)
    exact congrArg (· * _) (by rw [map_pow, map_neg, map_one])

/-- The restriction to a smaller open set. -/
def restrict (h : U ≤ V) (s : Y.TwistSection n V) : Y.TwistSection n U where
  coeff φ hφ := s.coeff φ (hφ.trans (OrderHomClass.mono _ h))
  coeff_change φ φ' f σ e hb he _ _ := s.coeff_change φ φ' f σ e hb he _ _

end TwistSection

/-- Let `i₁` and `i₂` make `Y` the disjoint union of `Y₁` and `Y₂`.  The section `s` on `Y` is the
product of the sections `s₁` and `s₂` on the parts: its coefficient in a frame made up of frames of
the parts is that of `s₁` times that of `s₂`, which passes the `k₁` lines of the first frame.  So it
is flipped if the first factor has odd lines. -/
def TwistSection.IsProduct {n : ℤ} {Y₁ Y₂ Y : OddFamily S} (i₁ : Isometry (.id S) Y₁ Y)
    (i₂ : Isometry (.id S) Y₂ Y) (s₁ : Y₁.TwistSection n U) (s₂ : Y₂.TwistSection n U)
    (s : Y.TwistSection n U) : Prop :=
  ∀ {T : Supermanifold.{u}} {k₁ k₂ : ℕ} (φ₁ : Y₁.Frame T k₁) (φ₂ : Y₂.Frame T k₂)
    (φ : Y.Frame T (k₁ + k₂)) (h₁ : φ₁.IsOver U) (h₂ : φ₂.IsOver U) (h : φ.IsOver U),
      φ₁.IsImage i₁ (Fin.castAdd k₂) φ → φ₂.IsImage i₂ (Fin.natAdd k₁) φ →
        s.coeff φ h = s₁.coeff φ₁ h₁ * (T.functions ⊤).parity^[n.natAbs * k₁] (s₂.coeff φ₂ h₂)

end OddFamily

/-- A `0|1`-dimensional Euclidean bordism over `X` parametrised by the supermanifold `S`: a family
over `S` of closed `0|1`-dimensional Euclidean supermanifolds, with its smooth map to `X`.  These
are the objects over `S` of the category of bordisms; its morphisms cover maps of the parameter
supermanifolds and are `EuclideanBordism.Hom`, its monoidal product is the disjoint union,
`EuclideanBordism.Union`.

See more: stolz-teichner-supersymmetric-field-theories p.55
See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.9
See more: stolz-teichner-supersymmetric-field-theories p.32
Convention: the definition at `d|δ = 0|1`, where source and target are empty, so the core, which is proper over `S`, is the whole family. -/
structure EuclideanBordism (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (S : Supermanifold.{u}) extends OddFamily S where
  isProperMap : IsProperMap proj.toContinuousMap
  /-- The map to `X`. -/
  toTarget : SheafMap I X total

namespace EuclideanBordism

/-- A morphism of families with maps to `X` covering `f : T → S`: an isometry over `f` that is
bijective on the fibres and compatible with the maps to `X`.  Those covering the identity are the
isometries over `S`.

See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.22
Convention: morphisms of bordisms are germs of isometries along the cores, here the whole families, so bijective on the fibres over the map of parameters; other maps of families of supermanifolds are no morphisms of bordisms. -/
@[ext]
structure Hom (f : Supermanifold.Hom T S) (B : EuclideanBordism I X T)
    (B' : EuclideanBordism I X S) extends OddFamily.Isometry f B.toOddFamily B'.toOddFamily where
  existsUnique : ∀ t y, B'.proj.toContinuousMap y = f.toContinuousMap t →
    ∃! x, B.proj.toContinuousMap x = t ∧ map.toContinuousMap x = y
  toTarget_comp : B'.toTarget.comp map = B.toTarget

variable {f : Supermanifold.Hom S' S} {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S}

theorem Hom.existsUnique_comp {g : Supermanifold.Hom T S'} {B'' : EuclideanBordism I X T}
    (h : Hom f B' B) (h' : Hom g B'' B') (t : T.space) (z : B.total.space)
    (hz : B.proj.toContinuousMap z = (f.comp g).toContinuousMap t) :
    ∃! x, B''.proj.toContinuousMap x = t ∧ (h.map.comp h'.map).toContinuousMap x = z := by
  obtain ⟨y, ⟨hy, hyz⟩, hyu⟩ := h.existsUnique _ z hz
  obtain ⟨x, ⟨hx, hxy⟩, hxu⟩ := h'.existsUnique t y hy
  refine ⟨x, ⟨hx, (congrArg h.map.toContinuousMap hxy).trans hyz⟩, fun x' hx' => hxu x'
    ⟨hx'.1, hyu _ ⟨?_, hx'.2⟩⟩⟩
  exact (congrArg (fun k : Supermanifold.Hom _ S' => k.toContinuousMap x') h'.proj_comp).trans
    (congrArg g.toContinuousMap hx'.1)

/-- The composite of two morphisms. -/
def Hom.comp {g : Supermanifold.Hom T S'} {B'' : EuclideanBordism I X T} (h : Hom f B' B)
    (h' : Hom g B'' B') : Hom (f.comp g) B'' B where
  toIsometry := h.toIsometry.comp h'.toIsometry
  existsUnique := h.existsUnique_comp h'
  toTarget_comp := (congrArg (SheafMap.comp · h'.map) h.toTarget_comp).trans h'.toTarget_comp

instance : Category (EuclideanBordism I X S) where
  Hom := Hom (Supermanifold.Hom.id S)
  id B := ⟨.id B.toOddFamily, fun _ y h => ⟨y, ⟨h, rfl⟩, fun _ hx => hx.2⟩, rfl⟩
  comp f g := g.comp f
  id_comp f := Hom.ext (Supermanifold.Hom.comp_id f.map)
  comp_id f := Hom.ext (Supermanifold.Hom.id_comp f.map)
  assoc _ _ _ := rfl

/-- The isometries `i₁` and `i₂` make `B` the disjoint union of `B₁` and `B₂`, the monoidal product
of bordisms over `S`. -/
def IsUnion {B₁ B₂ B : EuclideanBordism I X S}
    (i₁ : OddFamily.Isometry (.id S) B₁.toOddFamily B.toOddFamily)
    (i₂ : OddFamily.Isometry (.id S) B₂.toOddFamily B.toOddFamily) : Prop :=
  Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap) ∧
    B.toTarget.comp i₁.map = B₁.toTarget ∧ B.toTarget.comp i₂.map = B₂.toTarget

/-- A disjoint union of the bordisms `B₁` and `B₂` over `S`: the bordism `B` with isometries that
identify `B₁` and `B₂` with the two parts of `B`.  It is the monoidal product.

See more: stolz-teichner-supersymmetric-field-theories p.31
See more: stolz-teichner-supersymmetric-field-theories p.32 -/
structure Union (B₁ B₂ B : EuclideanBordism I X S) where
  /-- The isometry of the first bordism with a part of the union. -/
  left : OddFamily.Isometry (.id S) B₁.toOddFamily B.toOddFamily
  /-- The isometry of the second bordism with the other part. -/
  right : OddFamily.Isometry (.id S) B₂.toOddFamily B.toOddFamily
  isUnion : IsUnion left right

/-- The connected bordism given by one map `S × ℝ^{0|1} → X`. -/
def single (P : OddPath I X S) : EuclideanBordism I X S where
  toOddFamily := .line S
  isProperMap := isProperMap_id
  toTarget := .ofOddPath P

/-- The standard frame of a trivial family. -/
def singleFrame (P : OddPath I X S) : (single P).Frame S 1 :=
  ⟨⟨.id S, fun _ => .id (.line S)⟩, fun _ _ h => ⟨0, h.symm, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The bordism over `X` obtained from one over `Y` by a smooth map. -/
def push (B : EuclideanBordism J Y S) (g : C^∞⟮J, Y; I, X⟯) : EuclideanBordism I X S where
  toOddFamily := B.toOddFamily
  isProperMap := B.isProperMap
  toTarget := B.toTarget.push g

theorem Hom.push_toTarget (h : Hom f B' B) (g : C^∞⟮I, X; J, Y⟯) :
    (B.push g).toTarget.comp h.map = (B'.push g).toTarget :=
  congrArg (SheafMap.push · g) h.toTarget_comp

/-- A disjoint union of bordisms over `Y` as one of bordisms over `X`. -/
def Union.push {B₁ B₂ B : EuclideanBordism J Y S} (w : Union B₁ B₂ B) (g : C^∞⟮J, Y; I, X⟯) :
    Union (B₁.push g) (B₂.push g) (B.push g) :=
  ⟨w.left, w.right, w.isUnion.1, congrArg (SheafMap.push · g) w.isUnion.2.1,
    congrArg (SheafMap.push · g) w.isUnion.2.2⟩

end EuclideanBordism

end Supermanifold
