import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Polygons with labelled sides, glued with shifts

A scheme is a family of polygons, the sides of each read round it in a list, a side being a label
with a sense, and a shift in a group for each label. In its realisation there is a closed disc
for each polygon and each element of the group, and sides with one label and opposite senses
are glued backwards, from the sheet of an element to that of its product with the shift. The
group acts on the realisation from the left. Without shifts this is the usual surface of the
polygons, and with shifts it is a covering of it.

## Main definitions

* `Canon.PolygonScheme`: the polygons and shifts;
* `Canon.PolygonScheme.Realisation`: the glued space, with the action of the group;
* `Canon.PolygonScheme.desc`: an equivariant map given on the polygons;
* `Canon.PolygonScheme.Iso`: equivariant homeomorphisms, with `Canon.PolygonScheme.Iso.base` the
  homeomorphism of the unshifted spaces.
-/

noncomputable section

open Set Metric
open scoped Real

namespace Canon

/-- A side turned round. -/
def flipSide {α : Type*} (a : α × Bool) : α × Bool :=
  (a.1, !a.2)

@[simp]
theorem flipSide_flipSide {α : Type*} (a : α × Bool) : flipSide (flipSide a) = a := by
  simp [flipSide]

/-- The point at parameter `t` of the rim of a polygon with `n` sides, which has its corners at
the integers. -/
def polygonPoint (n : ℕ) (t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * π * (t / n)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

theorem continuous_polygonPoint (n : ℕ) : Continuous (polygonPoint n) := by
  unfold polygonPoint
  fun_prop

/-- The rim closes up. -/
theorem polygonPoint_self (n : ℕ) : polygonPoint n n = polygonPoint n 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine Subtype.ext ?_
    change (Circle.exp (2 * π * (n / n)) : ℂ) = Circle.exp (2 * π * ((0 : ℝ) / n))
    rw [div_self this, mul_one, zero_div, mul_zero, Circle.exp_two_pi, Circle.exp_zero]

/-- Polygons with labelled sides and a shift for each label. -/
structure PolygonScheme (ι α G : Type*) where
  /-- The sides of a polygon, read round it. -/
  word : ι → List (α × Bool)
  /-- The change of sheet through a side with positive sense. -/
  shift : α → G

namespace PolygonScheme

variable {ι ι' ι'' α α' α'' G : Type*} [Group G] (P : PolygonScheme ι α G)
  {Q : PolygonScheme ι' α' G} {R : PolygonScheme ι'' α'' G}

/-- The change of sheet through a side. -/
def weight (a : α × Bool) : G :=
  if a.2 then P.shift a.1 else (P.shift a.1)⁻¹

@[simp]
theorem weight_flipSide (a : α × Bool) : P.weight (flipSide a) = (P.weight a)⁻¹ := by
  rcases a with ⟨x, _ | _⟩ <;> simp [weight, flipSide]

/-- The polygon `i` has the side `a` in place `k`. -/
def IsSide (i : ι) (k : ℕ) (a : α × Bool) : Prop :=
  (P.word i)[k]? = some a

/-- Two points of the discs of the sheets are glued: they are corresponding points of sides with
one label and opposite senses, the second a shift further. -/
def Glue (x y : Σ _ : G × ι, closedBall (0 : ℂ) 1) : Prop :=
  ∃ g i j k l a s, P.IsSide i k a ∧ P.IsSide j l (flipSide a) ∧ s ∈ Icc (0 : ℝ) 1 ∧
    x = ⟨(g, i), polygonPoint (P.word i).length (k + s)⟩ ∧
    y = ⟨(g * P.weight a, j), polygonPoint (P.word j).length (l + (1 - s))⟩

/-- The glued space. -/
def Realisation : Type _ :=
  Quot P.Glue

instance : TopologicalSpace P.Realisation :=
  inferInstanceAs (TopologicalSpace (Quot P.Glue))

/-- The point of a polygon on a sheet. -/
def pt (g : G) (i : ι) (z : closedBall (0 : ℂ) 1) : P.Realisation :=
  Quot.mk _ ⟨(g, i), z⟩

theorem continuous_pt (g : G) (i : ι) : Continuous (P.pt g i) :=
  continuous_quot_mk.comp (continuous_sigmaMk (i := ((g, i) : G × ι)))

/-- Every point lies in a polygon on a sheet. -/
theorem exists_pt_eq (x : P.Realisation) : ∃ g i z, P.pt g i z = x := by
  induction x using Quot.ind with
  | mk p => exact ⟨p.1.1, p.1.2, p.2, rfl⟩

/-- A continuous function on the realisation is given on the discs. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : P.Realisation → X} :
    Continuous f ↔ ∀ g i, Continuous (f ∘ P.pt g i) :=
  ⟨fun h g i => h.comp (P.continuous_pt g i), fun h =>
    continuous_coinduced_dom.2 (continuous_sigma fun x => h x.1 x.2)⟩

/-- The two points of glued sides agree. -/
theorem pt_eq_of_isSide {i j : ι} {k l : ℕ} {a : α × Bool} (hk : P.IsSide i k a)
    (hl : P.IsSide j l (flipSide a)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (g : G) :
    P.pt g i (polygonPoint (P.word i).length (k + s)) =
      P.pt (g * P.weight a) j (polygonPoint (P.word j).length (l + (1 - s))) :=
  Quot.sound ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩

theorem glue_smul (g : G) {x y : Σ _ : G × ι, closedBall (0 : ℂ) 1} (h : P.Glue x y) :
    P.Glue ⟨(g * x.1.1, x.1.2), x.2⟩ ⟨(g * y.1.1, y.1.2), y.2⟩ := by
  obtain ⟨g', i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
  exact ⟨g * g', i, j, k, l, a, s, hk, hl, hs, rfl, by rw [mul_assoc]⟩

instance : SMul G P.Realisation :=
  ⟨fun g => Quot.map (fun x => ⟨(g * x.1.1, x.1.2), x.2⟩) fun _ _ => P.glue_smul g⟩

@[simp]
theorem smul_pt (g h : G) (i : ι) (z : closedBall (0 : ℂ) 1) :
    g • P.pt h i z = P.pt (g * h) i z :=
  rfl

instance : MulAction G P.Realisation where
  one_smul x := by
    obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
    rw [smul_pt, one_mul]
  mul_smul a b x := by
    obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
    simp [mul_assoc]

instance : ContinuousConstSMul G P.Realisation :=
  ⟨fun g => P.continuous_iff.2 fun h i => P.continuous_pt (g * h) i⟩

section desc

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- Maps on the polygons of the first sheet agree on glued sides. -/
def IsCompatible (f : ι → C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ ⦃i j k l a s⦄, P.IsSide i k a → P.IsSide j l (flipSide a) → s ∈ Icc (0 : ℝ) 1 →
    f i (polygonPoint (P.word i).length (k + s)) =
      P.weight a • f j (polygonPoint (P.word j).length (l + (1 - s)))

/-- The equivariant map with given values on the polygons of the first sheet. -/
def desc (f : ι → C(closedBall (0 : ℂ) 1, X)) (hf : P.IsCompatible f) : P.Realisation → X :=
  Quot.lift (fun x => x.1.1 • f x.1.2 x.2) fun x y h => by
    obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
    change g • _ = (g * _) • _
    rw [mul_smul, ← hf hk hl hs]

@[simp]
theorem desc_pt (f : ι → C(closedBall (0 : ℂ) 1, X)) (hf : P.IsCompatible f) (g : G) (i : ι)
    (z : closedBall (0 : ℂ) 1) : P.desc f hf (P.pt g i z) = g • f i z :=
  rfl

theorem continuous_desc [ContinuousConstSMul G X] (f : ι → C(closedBall (0 : ℂ) 1, X))
    (hf : P.IsCompatible f) : Continuous (P.desc f hf) :=
  P.continuous_iff.2 fun g i => (f i).continuous.const_smul g

theorem desc_smul (f : ι → C(closedBall (0 : ℂ) 1, X)) (hf : P.IsCompatible f) (g : G)
    (x : P.Realisation) : P.desc f hf (g • x) = g • P.desc f hf x := by
  obtain ⟨h, i, z, rfl⟩ := P.exists_pt_eq x
  simp [mul_smul]

end desc

/-- An equivariant homeomorphism of realisations. -/
structure Iso (P : PolygonScheme ι α G) (Q : PolygonScheme ι' α' G) extends
    P.Realisation ≃ₜ Q.Realisation where
  map_smul : ∀ (g : G) x, toFun (g • x) = g • toFun x

namespace Iso

variable {P}

/-- The identity. -/
protected def refl (P : PolygonScheme ι α G) : Iso P P :=
  ⟨Homeomorph.refl _, fun _ _ => rfl⟩

/-- The inverse. -/
protected def symm (e : Iso P Q) : Iso Q P where
  toHomeomorph := e.toHomeomorph.symm
  map_smul g y := e.toHomeomorph.symm_apply_eq.2 <| by
    exact ((e.map_smul g _).trans (congrArg (g • ·) (e.toHomeomorph.apply_symm_apply y))).symm

/-- The composite. -/
protected def trans (e : Iso P Q) (e' : Iso Q R) : Iso P R where
  toHomeomorph := e.toHomeomorph.trans e'.toHomeomorph
  map_smul g x := (congrArg e'.toFun (e.map_smul g x)).trans (e'.map_smul g _)

variable (f : ι → C(closedBall (0 : ℂ) 1, Q.Realisation))
  (f' : ι' → C(closedBall (0 : ℂ) 1, P.Realisation)) (hf : P.IsCompatible f)
  (hf' : Q.IsCompatible f') (h : ∀ i z, Q.desc f' hf' (f i z) = P.pt 1 i z)
  (h' : ∀ i z, P.desc f hf (f' i z) = Q.pt 1 i z)

/-- An equivariant homeomorphism from compatible maps on the polygons, each way. -/
def ofCellMaps : Iso P Q where
  toFun := P.desc f hf
  invFun := Q.desc f' hf'
  left_inv x := by
    obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
    rw [desc_pt, desc_smul, h, smul_pt, mul_one]
  right_inv x := by
    obtain ⟨g, i, z, rfl⟩ := Q.exists_pt_eq x
    rw [desc_pt, desc_smul, h', smul_pt, mul_one]
  continuous_toFun := P.continuous_desc f hf
  continuous_invFun := Q.continuous_desc f' hf'
  map_smul := P.desc_smul f hf

@[simp]
theorem ofCellMaps_pt (g : G) (i : ι) (z : closedBall (0 : ℂ) 1) :
    (ofCellMaps f f' hf hf' h h').toHomeomorph (P.pt g i z) = g • f i z :=
  rfl

end Iso

/-- The scheme without shifts. -/
def unshift : PolygonScheme ι α PUnit :=
  ⟨P.word, fun _ => 1⟩

/-- The realisation over that without shifts. -/
def proj : P.Realisation → P.unshift.Realisation :=
  Quot.map (fun x => ⟨(1, x.1.2), x.2⟩) fun x y h => by
    obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
    exact ⟨1, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩

@[simp]
theorem proj_pt (g : G) (i : ι) (z : closedBall (0 : ℂ) 1) :
    P.proj (P.pt g i z) = P.unshift.pt 1 i z :=
  rfl

theorem continuous_proj : Continuous P.proj :=
  P.continuous_iff.2 fun _ i => P.unshift.continuous_pt 1 i

@[simp]
theorem proj_smul (g : G) (x : P.Realisation) : P.proj (g • x) = P.proj x := by
  obtain ⟨h, i, z, rfl⟩ := P.exists_pt_eq x
  rfl

/-- The map of unshifted spaces under an equivariant map. -/
private def baseMap (e : Iso P Q) : P.unshift.Realisation → Q.unshift.Realisation :=
  Quot.lift (fun x => Q.proj (e.toHomeomorph (P.pt 1 x.1.2 x.2))) fun x y h => by
    obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
    have e₁ : P.pt 1 i (polygonPoint (P.word i).length (k + s)) =
        P.weight a • P.pt 1 j (polygonPoint (P.word j).length (l + (1 - s))) :=
      (P.pt_eq_of_isSide hk hl hs 1).trans (by rw [smul_pt, one_mul, mul_one])
    exact ((congrArg Q.proj ((congrArg e.toHomeomorph e₁).trans (e.map_smul _ _))).trans
      (Q.proj_smul _ _))

private theorem baseMap_proj (e : Iso P Q) (x : P.Realisation) :
    P.baseMap e (P.proj x) = Q.proj (e.toHomeomorph x) := by
  obtain ⟨g, i, z, rfl⟩ := P.exists_pt_eq x
  change Q.proj (e.toHomeomorph (P.pt 1 i z)) = _
  rw [show P.pt g i z = g • P.pt 1 i z by rw [smul_pt, mul_one],
    show e.toHomeomorph (g • _) = _ from e.map_smul _ _, proj_smul]
  rfl

private theorem exists_proj_eq (x : P.unshift.Realisation) : ∃ y, P.proj y = x := by
  obtain ⟨g, i, z, rfl⟩ := P.unshift.exists_pt_eq x
  exact ⟨P.pt 1 i z, rfl⟩

private theorem continuous_baseMap (e : Iso P Q) : Continuous (P.baseMap e) :=
  P.unshift.continuous_iff.2 fun _ i =>
    Q.continuous_proj.comp (e.toHomeomorph.continuous.comp (P.continuous_pt 1 i))

variable {P} in
/-- The homeomorphism of unshifted spaces under an equivariant one. -/
def Iso.base (e : Iso P Q) : P.unshift.Realisation ≃ₜ Q.unshift.Realisation where
  toFun := P.baseMap e
  invFun := Q.baseMap e.symm
  left_inv x := by
    obtain ⟨y, rfl⟩ := P.exists_proj_eq x
    rw [baseMap_proj, baseMap_proj]
    exact congrArg P.proj (e.toHomeomorph.symm_apply_apply y)
  right_inv x := by
    obtain ⟨y, rfl⟩ := Q.exists_proj_eq x
    rw [baseMap_proj, baseMap_proj]
    exact congrArg Q.proj (e.toHomeomorph.apply_symm_apply y)
  continuous_toFun := P.continuous_baseMap e
  continuous_invFun := Q.continuous_baseMap e.symm

variable {P} in
@[simp]
theorem Iso.base_proj (e : Iso P Q) (x : P.Realisation) :
    e.base (P.proj x) = Q.proj (e.toHomeomorph x) :=
  P.baseMap_proj e x

end PolygonScheme

end Canon
