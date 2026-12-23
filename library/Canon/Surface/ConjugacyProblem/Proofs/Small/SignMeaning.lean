/-
The sign of a witness says whether the map read in the sphere is isotopic to the identity.
-/
import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Lemmas.Surface.BirmanHilden.Orientation
import Canon.Lemmas.Topology.PlanarChartSign
import Canon.Surface.ConjugacyProblem.Proofs.Small.Sign

/-!
# What the sign of a witness says

A listed surface is read in the sphere by an injective map.  An ordered triangle with its corners
read as `0`, `1`, `i` gets a local sign, and triangles that turn the same way get the same sign.
So an encoded homeomorphism is, in the sphere, isotopic to the identity exactly when the sign of
a witness is positive.

* `cornerMap`, `openTriangle`: the triangles in coordinates.
* `IsSphereReading`: a reading of the surface in the sphere.
* `isotopicB_refl_iff_witnessSign`: what the sign of a witness says.

This file contains lemmas and auxiliary definitions only.
-/

open Complex Manifold3 OnePoint PLEncoding Set Topology
open scoped ComplexConjugate

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine map of the plane that takes `0`, `1`, `i` to three points. -/
def cornerMap (p a b : E) (z : ℂ) : E := (1 - z.re - z.im) • p + z.re • a + z.im • b

/-- The open triangle on `0`, `1`, `i`. -/
def openTriangle : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

theorem isOpen_openTriangle : IsOpen openTriangle :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (continuous_re.add continuous_im) continuous_const))

theorem isPreconnected_openTriangle : IsPreconnected openTriangle :=
  Convex.isPreconnected ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
    (convex_halfSpace_lt (f := fun z : ℂ => z.re + z.im) ⟨fun x y => by simp; ring,
      fun r x => by simp [mul_add]⟩ 1)))

theorem cornerMap_cornerMap (p a b : E) (u v w z : ℂ) :
    cornerMap p a b (cornerMap u v w z) = cornerMap (cornerMap p a b u) (cornerMap p a b v)
      (cornerMap p a b w) z := by
  simp only [cornerMap, add_re, smul_re, add_im, smul_im, smul_eq_mul]
  module

/-- The local sign of an affine map of the plane is the sign of its determinant. -/
theorem localSign_cornerMap {u v w : ℂ}
    (h : (v - u).re * (w - u).im - (v - u).im * (w - u).re ≠ 0) (z : ℂ) :
    localSign (cornerMap u v w) z =
      if 0 < (v - u).re * (w - u).im - (v - u).im * (w - u).re then 1 else -1 := by
  let L : ℂ →L[ℝ] ℂ := reCLM.smulRight (v - u) + imCLM.smulRight (w - u)
  have hL : L.det = (v - u).re * (w - u).im - (v - u).im * (w - u).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, L]
    ring
  have hg : HasFDerivAt (cornerMap u v w) L z := by
    refine (L.hasFDerivAt.add_const u).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y
    apply Complex.ext <;>
      simp [cornerMap, L] <;> ring
  split_ifs with hd
  · exact localSign_eq_one_of_hasFDerivAt hg (Filter.Eventually.of_forall fun y => by
      unfold cornerMap; fun_prop) (hL ▸ hd)
  · exact localSign_eq_neg_one_of_hasFDerivAt hg (hL ▸ lt_of_le_of_ne (not_lt.1 hd) h)

theorem injective_cornerMap {u v w : ℂ}
    (h : (v - u).re * (w - u).im - (v - u).im * (w - u).re ≠ 0) :
    Function.Injective (cornerMap u v w) := fun x y hxy => by
  have hr := congrArg Complex.re hxy
  have hi := congrArg Complex.im hxy
  simp only [cornerMap, add_re, smul_re, add_im, smul_im, smul_eq_mul, sub_re, sub_im] at hr hi h
  refine Complex.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)
  · linear_combination (w.im - u.im) * hr - (w.re - u.re) * hi
  · linear_combination (v.re - u.re) * hi - (v.im - u.im) * hr

/-- The reading of a point of the sphere in the plane. -/
def planeValue (x : OnePoint ℂ) : ℂ := x.elim 0 id

/-- An injective reading of the space of a list in the sphere, finite off the vertices. -/
structure IsSphereReading (c : ℕ × List (List ℕ)) (j : tetrahedraSpace c → OnePoint ℂ) : Prop where
  continuous : Continuous j
  injective : Function.Injective j
  ne_infty : ∀ x : tetrahedraSpace c, (∀ a, (x : Fin (c.1 + 1) → ℝ) ≠ labelPoint c.1 a) → j x ≠ ∞

variable {c : ℕ × List (List ℕ)} {j : tetrahedraSpace c → OnePoint ℂ}

open Classical in
/-- A reading, on the whole space of coordinates. -/
noncomputable def planeRead (j : tetrahedraSpace c → OnePoint ℂ) (x : Fin (c.1 + 1) → ℝ) : ℂ :=
  if h : x ∈ tetrahedraSpace c then planeValue (j ⟨x, h⟩) else 0

theorem planeRead_apply (x : tetrahedraSpace c) :
    planeRead j (x : Fin (c.1 + 1) → ℝ) = planeValue (j x) :=
  dif_pos x.2

/-- The points of the space that are not vertices. -/
def offVertices (c : ℕ × List (List ℕ)) : Set (Fin (c.1 + 1) → ℝ) :=
  {x | x ∈ tetrahedraSpace c ∧ ∀ a, x ≠ labelPoint c.1 a}

theorem IsSphereReading.continuousOn (hj : IsSphereReading c j) :
    ContinuousOn (planeRead j) (offVertices c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let ι : offVertices c → tetrahedraSpace c := fun x => ⟨x, x.2.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := ContinuousAt.comp (f := fun y => j (ι y))
    (Homeomorph.continuousAt_elim_zero (hj.ne_infty (ι x) x.2.2))
    ((hj.continuous.comp hι).continuousAt (x := x))
  exact h.congr (Filter.Eventually.of_forall fun y => (planeRead_apply (ι y)).symm)

theorem IsSphereReading.coe_planeRead (hj : IsSphereReading c j) {x : Fin (c.1 + 1) → ℝ}
    (hx : x ∈ offVertices c) : (planeRead j x : OnePoint ℂ) = j ⟨x, hx.1⟩ := by
  rw [planeRead, dif_pos hx.1]
  obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 (hj.ne_infty ⟨x, hx.1⟩ hx.2)
  rw [← hv]
  rfl

theorem IsSphereReading.injOn (hj : IsSphereReading c j) : InjOn (planeRead j) (offVertices c) :=
  fun _ hx _ hy h => congrArg Subtype.val (hj.injective
    ((hj.coe_planeRead hx).symm.trans ((congrArg _ h).trans (hj.coe_planeRead hy))))

theorem ne_labelPoint_of_lt_one {x : Fin (c.1 + 1) → ℝ} (i : Fin (c.1 + 1)) (h0 : 0 < x i)
    (h1 : x i < 1) (a : ℕ) : x ≠ labelPoint c.1 a := by
  rintro rfl
  simp only [labelPoint] at h0 h1
  split_ifs at h0 h1 <;> linarith

/-- The triangle of three labels in coordinates. -/
def triangleMap (n : ℕ) (t : OrderedTriangle) : ℂ → Fin (n + 1) → ℝ :=
  cornerMap (labelPoint n t.1) (labelPoint n t.2.1) (labelPoint n t.2.2)

theorem exists_of_isOrderedTriangle {t : OrderedTriangle} (h : isOrderedTriangle c t = true) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ (t.1 ≤ c.1 ∧ t.2.1 ≤ c.1 ∧ t.2.2 ≤ c.1) ∧
      ∃ m ∈ c.2, t.1 ∈ m ∧ t.2.1 ∈ m ∧ t.2.2 ∈ m := by
  simp only [isOrderedTriangle, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, hasLabel, faceLabels, decide_eq_true_eq, exists_eq_right,
    List.mem_filter, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, m, hm, ⟨⟨ha, ham⟩, hb, hbm⟩, hd, hdm⟩ := h
  exact ⟨h1, h2, h3, ⟨by omega, by omega, by omega⟩, m, hm, ham, hbm, hdm⟩

theorem combination_mem_space {m : List ℕ} (hm : m ∈ c.2) {a b d : ℕ}
    (hle : a ≤ c.1 ∧ b ≤ c.1 ∧ d ≤ c.1) (hmem : a ∈ m ∧ b ∈ m ∧ d ∈ m) {r s q : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : 0 ≤ q) (hsum : r + s + q = 1) :
    r • labelPoint c.1 a + s • labelPoint c.1 b + q • labelPoint c.1 d ∈ tetrahedraSpace c := by
  have key := (convex_faceSet c.1 m).sum_mem (t := Finset.univ) (w := ![r, s, q])
    (z := ![labelPoint c.1 a, labelPoint c.1 b, labelPoint c.1 d])
    (fun i _ => by fin_cases i <;> simpa)
    (by simpa [Fin.sum_univ_three] using hsum)
    (fun i _ => by
      fin_cases i
      exacts [labelPoint_mem hle.1 hmem.1, labelPoint_mem hle.2.1 hmem.2.1,
        labelPoint_mem hle.2.2 hmem.2.2])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at key
  exact faceSet_subset hm (List.Subset.refl m) key

theorem mapsTo_triangleMap {t : OrderedTriangle} (ht : isOrderedTriangle c t = true) :
    MapsTo (triangleMap c.1 t) openTriangle (offVertices c) := by
  obtain ⟨hab, had, hbd, hle, m, hm, hmem⟩ := exists_of_isOrderedTriangle ht
  rintro z ⟨hx, hy, hxy⟩
  refine ⟨combination_mem_space hm hle hmem (by linarith) hx.le hy.le (by ring),
    ne_labelPoint_of_lt_one ⟨t.2.1, by omega⟩ ?_ ?_⟩ <;>
    simp [triangleMap, cornerMap, labelPoint, Ne.symm hab, hbd] <;> linarith

theorem injective_triangleMap {t : OrderedTriangle} (ht : isOrderedTriangle c t = true) :
    Function.Injective (triangleMap c.1 t) := fun x y h => by
  obtain ⟨hab, had, hbd, hle, -⟩ := exists_of_isOrderedTriangle ht
  have hb := congrFun h ⟨t.2.1, by omega⟩
  have hd := congrFun h ⟨t.2.2, by omega⟩
  simp [triangleMap, cornerMap, labelPoint, Ne.symm hab, hbd, Ne.symm hbd, Ne.symm had] at hb hd
  exact Complex.ext hb hd

theorem continuous_triangleMap (n : ℕ) (t : OrderedTriangle) : Continuous (triangleMap n t) := by
  unfold triangleMap cornerMap
  fun_prop

/-- The centre of the triangle on `0`, `1`, `i`. -/
noncomputable def triangleCentre : ℂ := ⟨1 / 4, 1 / 4⟩

theorem triangleCentre_mem : triangleCentre ∈ openTriangle := by
  norm_num [triangleCentre, openTriangle]

/-- The sign of a triangle in the sphere. -/
noncomputable def triangleSign (j : tetrahedraSpace c → OnePoint ℂ) (t : OrderedTriangle) : ℝ :=
  localSign (planeRead j ∘ triangleMap c.1 t) triangleCentre

theorem IsSphereReading.localSign_triangle (hj : IsSphereReading c j) {t : OrderedTriangle}
    (ht : isOrderedTriangle c t = true) {z : ℂ} (hz : z ∈ openTriangle) :
    localSign (planeRead j ∘ triangleMap c.1 t) z = triangleSign j t :=
  localSign_eq_of_isPreconnected isOpen_openTriangle
    (hj.continuousOn.comp (continuous_triangleMap c.1 t).continuousOn (mapsTo_triangleMap ht))
    (hj.injOn.comp (injective_triangleMap ht).injOn (mapsTo_triangleMap ht))
    isPreconnected_openTriangle subset_rfl hz triangleCentre_mem

/-- Changing the coordinates of a triangle multiplies the sign by the sign of the change. -/
theorem IsSphereReading.localSign_comp_cornerMap (hj : IsSphereReading c j) {t : OrderedTriangle}
    (ht : isOrderedTriangle c t = true) {u v w : ℂ}
    (h : (v - u).re * (w - u).im - (v - u).im * (w - u).re ≠ 0) {z : ℂ}
    (hz : cornerMap u v w z ∈ openTriangle) :
    localSign (planeRead j ∘ triangleMap c.1 t ∘ cornerMap u v w) z =
      triangleSign j t *
        if 0 < (v - u).re * (w - u).im - (v - u).im * (w - u).re then 1 else -1 := by
  have hc : Continuous (cornerMap u v w) := by unfold cornerMap; fun_prop
  rw [← Function.comp_assoc, Complex.localSign_comp isOpen_univ hc.continuousOn
    (injective_cornerMap h).injOn isOpen_openTriangle
    (hj.continuousOn.comp (continuous_triangleMap c.1 t).continuousOn (mapsTo_triangleMap ht))
    (hj.injOn.comp (injective_triangleMap ht).injOn (mapsTo_triangleMap ht)) (mem_univ z) hz,
    hj.localSign_triangle ht hz, localSign_cornerMap h]

/-- Triangles that turn the same way have the same sign. -/
theorem IsSphereReading.triangleSign_eq_of_sameTurn (hj : IsSphereReading c j)
    {t t' : OrderedTriangle} (ht : isOrderedTriangle c t = true)
    (ht' : isOrderedTriangle c t' = true) (h : sameTurn t t' = true) :
    triangleSign j t' = triangleSign j t := by
  simp only [sameTurn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · have hmap : triangleMap c.1 t' = triangleMap c.1 t ∘ cornerMap 1 I 0 := funext fun z => by
      rw [Function.comp_apply, triangleMap, triangleMap, cornerMap_cornerMap, h]
      simp [cornerMap]
    rw [triangleSign, hmap, hj.localSign_comp_cornerMap ht (by norm_num) (by
      norm_num [triangleCentre, cornerMap, openTriangle])]
    norm_num
  obtain ⟨hab, had, hbd, hle, m, hm, hmem⟩ := exists_of_isOrderedTriangle ht
  obtain ⟨a, b, d⟩ := t
  obtain ⟨b', a', x⟩ := t'
  obtain ⟨-, hbx, hax, hle', m', hm', hmem'⟩ := exists_of_isOrderedTriangle ht'
  simp only at h1 h2 h3 hab had hbd hle hmem hbx hax hle' hmem'
  subst b'
  subst a'
  let π : ℂ → Fin (c.1 + 1) → ℝ := fun z => (1 - z.re - |z.im|) • labelPoint c.1 b +
    z.re • labelPoint c.1 a + (max z.im 0) • labelPoint c.1 d +
      (max (-z.im) 0) • labelPoint c.1 x
  let W : Set ℂ := {z | 0 < z.re ∧ z.re + |z.im| < 1}
  have hπ : Continuous π := by fun_prop
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_re.add continuous_im.abs) continuous_const)
  have hup : ∀ z : ℂ, 0 ≤ z.im → π z = triangleMap c.1 (b, a, d) z := fun z hz => by
    simp [π, triangleMap, cornerMap, max_eq_left hz, max_eq_right (neg_nonpos.2 hz),
      abs_of_nonneg hz]
  have hdown : ∀ z : ℂ, z.im ≤ 0 → π z = triangleMap c.1 (b, a, x) (conj z) := fun z hz => by
    simp [π, triangleMap, cornerMap, max_eq_right hz, max_eq_left (neg_nonneg.2 hz),
      abs_of_nonpos hz]
  have hmaps : MapsTo π W (offVertices c) := fun z hz => by
    refine ⟨?_, ne_labelPoint_of_lt_one ⟨a, by omega⟩ ?_ ?_⟩
    · rcases le_total 0 z.im with h | h
      · rw [hup z h]
        exact combination_mem_space hm ⟨hle.2.1, hle.1, hle.2.2⟩ ⟨hmem.2.1, hmem.1, hmem.2.2⟩
          (by have := hz.2; rw [abs_of_nonneg h] at this; linarith) hz.1.le h (by ring)
      · rw [hdown z h]
        exact combination_mem_space hm' hle' hmem'
          (by have := hz.2; rw [abs_of_nonpos h] at this; simp; linarith) (by simp [hz.1.le])
          (by simp [h]) (by simp; ring)
    · simpa [π, labelPoint, hab, had, hax] using hz.1
    · simp [π, labelPoint, hab, had, hax]
      linarith [hz.2, abs_nonneg z.im]
  have hinj : InjOn π W := fun z _ z' _ he => by
    have hre := congrFun he ⟨a, by omega⟩
    have hpos := congrFun he ⟨d, by omega⟩
    have hneg := congrFun he ⟨x, by omega⟩
    simp [π, labelPoint, hab, had, hax, Ne.symm had, Ne.symm hbd, Ne.symm hax, Ne.symm hbx, h3,
      Ne.symm h3] at hre hpos hneg
    exact Complex.ext hre (by
      linarith [max_zero_sub_max_neg_zero_eq_self z.im, max_zero_sub_max_neg_zero_eq_self z'.im])
  have hconv : Convex ℝ W := fun p hp q hq r s hr hs hrs => by
    have habs := abs_add_le (r * p.im) (s * q.im)
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] at habs
    have hp1 : r * (p.re + |p.im|) ≤ r * 1 := mul_le_mul_of_nonneg_left hp.2.le hr
    refine ⟨?_, ?_⟩
    · show 0 < (r • p + s • q).re
      rcases hr.lt_or_eq with hr' | rfl
      · simp; nlinarith [hp.1, hq.1, mul_pos hr' hp.1]
      · simp [show s = 1 by linarith, hq.1]
    · show (r • p + s • q).re + |(r • p + s • q).im| < 1
      simp only [add_re, smul_re, add_im, smul_im, smul_eq_mul]
      rcases hs.lt_or_eq with hs' | rfl
      · nlinarith [hq.2]
      · have hr1 : r = 1 := by linarith
        subst hr1
        simp only [one_mul, zero_mul, add_zero] at habs ⊢
        exact hp.2
  have hc := hj.continuousOn.comp hπ.continuousOn hmaps
  have hi := hj.injOn.comp hinj hmaps
  have hq : (⟨1 / 4, -1 / 4⟩ : ℂ) ∈ W := by norm_num [W]
  have hp : triangleCentre ∈ W := by norm_num [W, triangleCentre]
  have key := localSign_eq_of_isPreconnected hW hc hi hconv.isPreconnected subset_rfl hp hq
  have eup : planeRead j ∘ π =ᶠ[𝓝 triangleCentre]
      planeRead j ∘ triangleMap c.1 (a, b, d) ∘ cornerMap 1 0 I := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
      triangleCentre_mem.2.1] with z hz
    simp only [Function.comp_apply, hup z hz.le, triangleMap, cornerMap_cornerMap]
    simp [cornerMap]
  have edown : planeRead j ∘ π =ᶠ[𝓝 (⟨1 / 4, -1 / 4⟩ : ℂ)]
      planeRead j ∘ triangleMap c.1 (b, a, x) ∘ cornerMap 0 1 (-I) := by
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds
      (show (⟨1 / 4, -1 / 4⟩ : ℂ).im < 0 by norm_num)] with z hz
    simp only [Function.comp_apply, hdown z hz.le]
    congr 2
    apply Complex.ext <;> simp [cornerMap]
  rw [localSign_congr eup, localSign_congr edown,
    hj.localSign_comp_cornerMap ht (by norm_num) (by
      norm_num [triangleCentre, cornerMap, openTriangle]),
    hj.localSign_comp_cornerMap ht' (by norm_num) (by norm_num [cornerMap, openTriangle])] at key
  norm_num at key
  exact key.symm

/-- The chain of a witness keeps the sign. -/
theorem IsSphereReading.triangleSign_chain (hj : IsSphereReading c j) {l : List OrderedTriangle}
    (h : checksChain c l = true) :
    isOrderedTriangle c (l.getD 0 (0, 0, 0)) = true ∧
      isOrderedTriangle c (l.getD (l.length - 1) (0, 0, 0)) = true ∧
      triangleSign j (l.getD (l.length - 1) (0, 0, 0)) = triangleSign j (l.getD 0 (0, 0, 0)) := by
  simp only [checksChain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hne, hall⟩, hstep⟩ := h
  have hget : ∀ i < l.length, isOrderedTriangle c (l.getD i (0, 0, 0)) = true := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hall _ (List.getElem_mem hi)
  refine ⟨hget 0 (by omega), hget _ (by omega), ?_⟩
  have : ∀ i, i < l.length →
      triangleSign j (l.getD i (0, 0, 0)) = triangleSign j (l.getD 0 (0, 0, 0)) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hj.triangleSign_eq_of_sameTurn (hget i (by omega)) (hget (i + 1) hi)
        (hstep i (by omega)), ih (by omega)]
  exact this _ (by omega)

/-- A listed point of a triangle is the image of its coordinates in the model triangle. -/
theorem triangleMap_coords {P L : List (List ℕ)} (hP : IsRationalSubdivision c P L) {i a b d : ℕ}
    (hlt : i < P.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hle : a ≤ c.1 ∧ b ≤ c.1 ∧ d ≤ c.1)
    (hi : (P.getD i []).sum = (P.getD i []).getD a 0 + (P.getD i []).getD b 0 +
      (P.getD i []).getD d 0) :
    triangleMap c.1 (a, b, d) ⟨((P.getD i []).getD b 0 : ℝ) / (P.getD i []).sum,
      ((P.getD i []).getD d 0 : ℝ) / (P.getD i []).sum⟩ = point c.1 P i := by
  set r : ℕ → ℕ → ℕ := fun i k => (P.getD i []).getD k 0
  set C : ℕ → ℂ := fun i => ⟨(r i b : ℝ) / (P.getD i []).sum, (r i d : ℝ) / (P.getD i []).sum⟩
  show triangleMap c.1 (a, b, d) (C i) = _
  replace hi : (P.getD i []).sum = r i a + r i b + r i d := hi
  funext k
  have h0 : ∀ k : ℕ, k ≠ a → k ≠ b → k ≠ d → r i k = 0 := fun k hka hkb hkd => by
    set l := P.getD i []
    by_cases hk : k < l.length
    · have hl : l.length = c.1 + 1 := (length_of_subdivision hP hlt).1
      have e : l.sum = ∑ x : Fin l.length, l.getD x 0 := by
        conv_lhs => rw [← List.ofFn_getElem (xs := l), List.sum_ofFn]
        simp [List.getD_eq_getElem?_getD]
      let S : Finset (Fin l.length) :=
        {⟨a, by omega⟩, ⟨b, by omega⟩, ⟨d, by omega⟩}
      have hS : ∑ x ∈ S, l.getD x 0 = r i a + r i b + r i d := by
        rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair (by simp [hbd])]
        simp [r, add_assoc]
        rfl
      have := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := fun x => l.getD x 0)
        (Finset.subset_univ S)
      have hz : ∑ x ∈ Finset.univ \ S, l.getD x 0 = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 hz ⟨k, hk⟩ (by simp [S, hka, hkb, hkd])
    · exact List.getD_eq_default _ _ (not_lt.1 hk)
  have hs' : ((P.getD i []).sum : ℝ) ≠ 0 := by
    exact_mod_cast (length_of_subdivision hP hlt).2
  have hsR : ((P.getD i []).sum : ℝ) = r i a + r i b + r i d := by exact_mod_cast hi
  have hk : point c.1 P i k = (r i k : ℝ) / (P.getD i []).sum := rfl
  rw [hk]
  by_cases hka : (k : ℕ) = a
  · simp [-Nat.cast_list_sum, -List.getD_eq_getElem?_getD, triangleMap, cornerMap, labelPoint,
      C, hka, hab, had]
    field_simp
    linarith
  · by_cases hkb : (k : ℕ) = b
    · simp [-Nat.cast_list_sum, -List.getD_eq_getElem?_getD, triangleMap, cornerMap, labelPoint,
        C, hkb, Ne.symm hab, hbd]
    · by_cases hkd : (k : ℕ) = d
      · simp [-Nat.cast_list_sum, -List.getD_eq_getElem?_getD, triangleMap, cornerMap, labelPoint,
          C, hkd, Ne.symm had, Ne.symm hbd]
      · simp [triangleMap, cornerMap, labelPoint, hka, hkb, hkd, h0 k hka hkb hkd]

/-- Three rational points in a triangle, in the coordinates of the triangle. -/
theorem exists_coords {P L : List (List ℕ)} (hP : IsRationalSubdivision c P L)
    {t w : OrderedTriangle} (ht : isOrderedTriangle c t = true)
    (hw : w.1 < P.length ∧ w.2.1 < P.length ∧ w.2.2 < P.length) (hs : spansIn P t w = true) :
    ∃ u v q : ℂ, (v - u).re * (q - u).im - (v - u).im * (q - u).re ≠ 0 ∧
      (0 < (v - u).re * (q - u).im - (v - u).im * (q - u).re ↔ turnsWith P t w = true) ∧
      MapsTo (cornerMap u v q) openTriangle openTriangle ∧
      triangleMap c.1 t u = point c.1 P w.1 ∧ triangleMap c.1 t v = point c.1 P w.2.1 ∧
      triangleMap c.1 t q = point c.1 P w.2.2 := by
  obtain ⟨hab, had, hbd, hle, -⟩ := exists_of_isOrderedTriangle ht
  simp only [spansIn, liesIn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hdet⟩ := hs
  obtain ⟨a, b, d⟩ := t
  simp only at hab had hbd hle
  set r : ℕ → ℕ → ℕ := fun i k => (P.getD i []).getD k 0
  set C : ℕ → ℂ := fun i => ⟨(r i b : ℝ) / (P.getD i []).sum, (r i d : ℝ) / (P.getD i []).sum⟩
  have hpos : ∀ i, i < P.length → (0 : ℝ) < (P.getD i []).sum := fun i hi => by
    exact_mod_cast Nat.pos_of_ne_zero (length_of_subdivision hP hi).2
  have hsum : ∀ i, (P.getD i []).sum = r i a + r i b + r i d →
      i < P.length → triangleMap c.1 (a, b, d) (C i) = point c.1 P i :=
    fun i hi hlt => triangleMap_coords hP hlt hab had hbd hle hi
  obtain ⟨i₁, i₂, i₃⟩ := w
  have e1 : (P.getD i₁ []).sum = r i₁ a + r i₁ b + r i₁ d := h1
  have e2 : (P.getD i₂ []).sum = r i₂ a + r i₂ b + r i₂ d := h2
  have e3 : (P.getD i₃ []).sum = r i₃ a + r i₃ b + r i₃ d := h3
  have p1 := hpos i₁ hw.1
  have p2 := hpos i₂ hw.2.1
  have p3 := hpos i₃ hw.2.2
  have eR1 : ((P.getD i₁ []).sum : ℝ) = r i₁ a + r i₁ b + r i₁ d := by exact_mod_cast e1
  have eR2 : ((P.getD i₂ []).sum : ℝ) = r i₂ a + r i₂ b + r i₂ d := by exact_mod_cast e2
  have eR3 : ((P.getD i₃ []).sum : ℝ) = r i₃ a + r i₃ b + r i₃ d := by exact_mod_cast e3
  set T := turnParts P (a, b, d) (i₁, i₂, i₃)
  have hD : ((C i₂ - C i₁).re * (C i₃ - C i₁).im - (C i₂ - C i₁).im * (C i₃ - C i₁).re) *
      ((P.getD i₁ []).sum * (P.getD i₂ []).sum * (P.getD i₃ []).sum) =
        (T.1 : ℝ) - T.2 := by
    simp only [T, turnParts, detPos, detNeg, coordsIn, C, Complex.sub_re, Complex.sub_im]
    push_cast [-Nat.cast_list_sum]
    simp only [r] at eR1 eR2 eR3 ⊢
    field_simp
    rw [eR1, eR2, eR3]
    ring
  have hne : (T.1 : ℝ) - T.2 ≠ 0 := fun e => hdet (by exact_mod_cast sub_eq_zero.1 e)
  have hprod := mul_pos (mul_pos p1 p2) p3
  refine ⟨C i₁, C i₂, C i₃, fun e => hne (by rw [← hD, e, zero_mul]), ?_, ?_,
    hsum i₁ e1 hw.1, hsum i₂ e2 hw.2.1, hsum i₃ e3 hw.2.2⟩
  · simp only [turnsWith, decide_eq_true_eq]
    rw [← Nat.cast_lt (α := ℝ), ← sub_pos (a := (T.1 : ℝ)), ← hD, mul_pos_iff_of_pos_right hprod]
  · rintro z ⟨hz1, hz2, hz3⟩
    have hcol : ∀ k, (k = a ∨ k = b ∨ k = d) → 0 < r i₁ k ∨ 0 < r i₂ k ∨ 0 < r i₃ k := by
      intro k hk
      by_contra hall
      simp only [not_or, not_lt, Nat.le_zero] at hall
      apply hdet
      simp only [r] at hall
      rcases hk with rfl | rfl | rfl <;>
        simp only [T, turnParts, detPos, detNeg, coordsIn, hall.1, hall.2.1, hall.2.2] <;> ring
    have hk : ∀ k, (k = a ∨ k = b ∨ k = d) → (0 : ℝ) < (1 - z.re - z.im) *
        ((r i₁ k : ℝ) / (P.getD i₁ []).sum) + z.re * ((r i₂ k : ℝ) / (P.getD i₂ []).sum) +
          z.im * ((r i₃ k : ℝ) / (P.getD i₃ []).sum) := fun k hk => by
      have n1 : (0 : ℝ) ≤ (r i₁ k : ℝ) / (P.getD i₁ []).sum := by positivity
      have n2 : (0 : ℝ) ≤ (r i₂ k : ℝ) / (P.getD i₂ []).sum := by positivity
      have n3 : (0 : ℝ) ≤ (r i₃ k : ℝ) / (P.getD i₃ []).sum := by positivity
      have w1 : 0 < 1 - z.re - z.im := by linarith
      rcases hcol k hk with h | h | h <;> positivity
    have ka := hk a (Or.inl rfl)
    have kb := hk b (Or.inr (Or.inl rfl))
    have kd := hk d (Or.inr (Or.inr rfl))
    have one : ∀ {i}, (0 : ℝ) < (P.getD i []).sum →
        ((P.getD i []).sum : ℝ) = r i a + r i b + r i d →
        (r i a : ℝ) / (P.getD i []).sum =
          1 - (r i b : ℝ) / (P.getD i []).sum - (r i d : ℝ) / (P.getD i []).sum := by
      intro i hi hi'
      field_simp
      linarith
    rw [one p1 eR1, one p2 eR2, one p3 eR3] at ka
    refine ⟨?_, ?_, ?_⟩ <;> simp [-Nat.cast_list_sum, -List.getD_eq_getElem?_getD, cornerMap, C] <;>
      linarith

theorem IsSphereReading.localSign_points (hj : IsSphereReading c j) {P L : List (List ℕ)}
    (hP : IsRationalSubdivision c P L) {t w : OrderedTriangle} (ht : isOrderedTriangle c t = true)
    (hw : w.1 < P.length ∧ w.2.1 < P.length ∧ w.2.2 < P.length) (hs : spansIn P t w = true) :
    MapsTo (cornerMap (point c.1 P w.1) (point c.1 P w.2.1) (point c.1 P w.2.2)) openTriangle
        (offVertices c) ∧
      InjOn (cornerMap (point c.1 P w.1) (point c.1 P w.2.1) (point c.1 P w.2.2)) openTriangle ∧
      localSign (planeRead j ∘ cornerMap (point c.1 P w.1) (point c.1 P w.2.1) (point c.1 P w.2.2))
        triangleCentre = triangleSign j t * if turnsWith P t w = true then 1 else -1 := by
  obtain ⟨u, v, q, hne, hiff, hmaps, hu, hv, hq⟩ := exists_coords hP ht hw hs
  have e : cornerMap (point c.1 P w.1) (point c.1 P w.2.1) (point c.1 P w.2.2) =
      triangleMap c.1 t ∘ cornerMap u v q := funext fun z => by
    rw [Function.comp_apply, triangleMap, cornerMap_cornerMap, ← hu, ← hv, ← hq]
    rfl
  rw [e]
  refine ⟨(mapsTo_triangleMap ht).comp hmaps,
    ((injective_triangleMap ht).comp (injective_cornerMap hne)).injOn, ?_⟩
  rw [hj.localSign_comp_cornerMap ht hne (hmaps triangleCentre_mem)]
  simp only [hiff]

theorem cornerMap_eq_sum {c : ℕ × List (List ℕ)} (P : List (List ℕ)) {l : List ℕ}
    {i₁ i₂ i₃ : ℕ} (h₁ : i₁ ∈ l) (h₂ : i₂ ∈ l) (h₃ : i₃ ∈ l) (z : ℂ) :
    cornerMap (point c.1 P i₁) (point c.1 P i₂) (point c.1 P i₃) z = ∑ i ∈ l.toFinset,
      ((if i = i₁ then 1 - z.re - z.im else 0) + (if i = i₂ then z.re else 0) +
        if i = i₃ then z.im else 0) • point c.1 P i := by
  simp [cornerMap, add_smul, Finset.sum_add_distrib, ite_smul, h₁, h₂, h₃]

/-- **The sign of a witness.**  A homeomorphism of the sphere that is the encoded map in a
reading is isotopic to the identity exactly when the sign of a witness is positive. -/
theorem isotopicB_refl_iff_witnessSign (hj : IsSphereReading c j)
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (h : IsEncodingOf c e f) {w : SignWitness}
    (hw : checksWitness c e w = true) (g : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hg : ∀ x, g (j x) = j (f x)) :
    g.IsotopicB (Homeomorph.refl _) ↔ witnessSign e w = true := by
  simp only [checksWitness, Bool.and_eq_true, List.any_eq_true, hasLabel, decide_eq_true_eq,
    exists_eq_right] at hw
  obtain ⟨⟨⟨hchain, l, hl, ⟨h₁, h₂⟩, h₃⟩, hsP⟩, hsQ⟩ := hw
  obtain ⟨hfirst, hlast, hsign⟩ := hj.triangleSign_chain hchain
  obtain ⟨hP, hQ, hlin⟩ := h
  have hltP := hP.2.1
  have hltQ := hQ.2.1
  obtain ⟨hPm, hPi, hPs⟩ := hj.localSign_points hP hfirst
    ⟨hltP l hl _ h₁, hltP l hl _ h₂, hltP l hl _ h₃⟩ hsP
  obtain ⟨hQm, -, hQs⟩ := hj.localSign_points hQ hlast
    ⟨hltQ l hl _ h₁, hltQ l hl _ h₂, hltQ l hl _ h₃⟩ hsQ
  set A := cornerMap (point c.1 e.1 w.2.1) (point c.1 e.1 w.2.2.1) (point c.1 e.1 w.2.2.2)
  set B := cornerMap (point c.1 e.2.1 w.2.1) (point c.1 e.2.1 w.2.2.1) (point c.1 e.2.1 w.2.2.2)
  set k : ℂ → ℂ := fun z => planeValue (g z)
  have hfB : ∀ z (hz : z ∈ openTriangle),
      f ⟨A z, (hPm hz).1⟩ = ⟨B z, (hQm hz).1⟩ := fun z hz => by
    obtain ⟨hz1, hz2, hz3⟩ := hz
    refine Subtype.ext ((hlin l hl (fun i => (if i = w.2.1 then 1 - z.re - z.im else 0) +
      (if i = w.2.2.1 then z.re else 0) + if i = w.2.2.2 then z.im else 0) (fun i => ?_) ?_
      ⟨A z, _⟩ (cornerMap_eq_sum e.1 h₁ h₂ h₃ z)).trans (cornerMap_eq_sum e.2.1 h₁ h₂ h₃ z).symm)
    · exact add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
        (by split_ifs <;> linarith)
    · simp [Finset.sum_add_distrib, h₁, h₂, h₃]
      ring
  have hval : ∀ z ∈ openTriangle, g (planeRead j (A z)) = (planeRead j (B z) : OnePoint ℂ) :=
    fun z hz => by rw [hj.coe_planeRead (hPm hz), hj.coe_planeRead (hQm hz), hg, hfB z hz]
  set x := planeRead j (A triangleCentre)
  have hx : g x ≠ ∞ := by
    rw [hval _ triangleCentre_mem]
    exact coe_ne_infty _
  obtain ⟨hopen, hkc, hki⟩ := Homeomorph.isOpen_continuousOn_injOn_plane g
  have hcA : Continuous A := by unfold A cornerMap; fun_prop
  have hcomp := Complex.localSign_comp (g := planeRead j ∘ A) (k := k) isOpen_openTriangle
    (hj.continuousOn.comp hcA.continuousOn hPm) (hj.injOn.comp hPi hPm) hopen hkc hki
    triangleCentre_mem hx
  rw [localSign_congr (g' := planeRead j ∘ B) (by
    filter_upwards [isOpen_openTriangle.mem_nhds triangleCentre_mem] with z hz
    simp only [Function.comp_apply, k, hval z hz]
    rfl), hPs, hQs, hsign] at hcomp
  have hk : localSign k x = if witnessSign e w = true then 1 else -1 := by
    have hcases : ∀ (s₁ s₂ : Bool) (T K : ℝ), (T = 1 ∨ T = -1) → (K = 1 ∨ K = -1) →
        (T * if s₂ = true then 1 else -1) = K * (T * if s₁ = true then 1 else -1) →
          K = if s₁ = s₂ then 1 else -1 := by
      rintro (_ | _) (_ | _) T K (rfl | rfl) (rfl | rfl) <;> norm_num
    simpa [witnessSign, firstTriangle, lastTriangle] using hcases _ _ _ _
      (localSign_eq_one_or _ _) (localSign_eq_one_or k x) hcomp
  rw [Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt g hx]
  have hdef : localSign k x = 1 ↔ IsOrientationPreservingAt (fun z : ℂ => (g z).elim 0 id) x := by
    show localSign k x = 1 ↔ IsOrientationPreservingAt k x
    unfold localSign
    split_ifs with hp
    · exact iff_of_true rfl hp
    · exact iff_of_false (by norm_num) hp
  rw [← hdef, hk]
  split_ifs with hs <;> norm_num [hs]

end NormalSurfaces.Conjugacy
