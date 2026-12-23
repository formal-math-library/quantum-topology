/-
Orientations of the regions of a polyhedron made of convex pieces.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlaneGeneric
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Polyhedra made of convex pieces

A polyhedron covered by embedded convex pieces of the plane has a triangulation in which every
piece is a full subcomplex with an affine chart on each face.  A triangle lies in one piece only
and gets the sign of its area there.  An edge in the boundary of a piece has triangles of that
piece on one side only, by convexity, so an edge in two triangles of different pieces is a segment
of exactly these two, where the pieces lie on opposite sides.

## Main results

* `HandleCalculus.Shadow.exists_regionOrientation_of_convexPieces`: such a polyhedron has
  orientations of all regions.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex
open Canon (IsPiecewiseAffineOn openFace)
open Canon.Link (planeCross)

namespace HandleCalculus.Shadow

/-- Twice the signed area of a triangle in the plane. -/
def signedArea (p : Fin 3 → ℝ × ℝ) : ℝ :=
  planeCross (p 1 - p 0) (p 2 - p 0)

/-- Reordering a triangle multiplies its signed area by the sign. -/
theorem signedArea_comp_perm (p : Fin 3 → ℝ × ℝ) (π : Equiv.Perm (Fin 3)) :
    signedArea (p ∘ π) = (Equiv.Perm.sign π : ℤ) * signedArea p := by
  have h : ∀ q : Fin 3 → ℝ × ℝ,
      signedArea q = Matrix.det (Matrix.of fun k => ![1, (q k).1, (q k).2]) := fun q => by
    rw [signedArea, Matrix.det_fin_three]
    simp [planeCross]
    ring
  rw [h, h]
  exact Matrix.det_permute π (Matrix.of fun k => ![1, (p k).1, (p k).2])

/-- The signed area, seen from the side opposite the first corner. -/
theorem signedArea_cons (a x y : ℝ × ℝ) : signedArea ![a, x, y] = planeCross (y - x) (a - x) := by
  simp [signedArea, planeCross]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine map takes a combination of three points to that of their images. -/
theorem affineMap_combination {F : Type*} [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F)
    {p q r : ℝ} (h : p + q + r = 1) (a x y : E) :
    A (p • a + q • x + r • y) = p • A a + q • A x + r • A y := by
  rw [A.decomp]
  simp only [Pi.add_apply, map_add, map_smul, smul_add]
  have h1 : A 0 = p • A 0 + q • A 0 + r • A 0 := by rw [← add_smul, ← add_smul, h, one_smul]
  conv_lhs => rw [h1]
  abel

/-- A triangle that an affine map embeds in a convex set of the plane has non-zero area there and
its centre in the interior. -/
theorem signedArea_ne_zero_and_centre_mem_interior {C : Set (ℝ × ℝ)}
    {a x y : E} (hv : AffineIndependent ℝ ![a, x, y]) (A : E →ᵃ[ℝ] ℝ × ℝ) {S : Set E}
    (hS : Convex ℝ S) (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hA : InjOn A S)
    (hAC : MapsTo A S C) :
    signedArea ![A a, A x, A y] ≠ 0 ∧
      A ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y) ∈ interior C := by
  set d := signedArea ![A a, A x, A y]
  set e₁ := A x - A a
  set e₂ := A y - A a
  have hd : d = planeCross e₁ e₂ := rfl
  -- points of the triangle near the centre
  have hin : ∀ s t : ℝ, |s| < 1 / 6 → |t| < 1 / 6 →
      (1 / 3 - s - t) • a + (1 / 3 + s) • x + (1 / 3 + t) • y ∈ S := fun s t hs ht => by
    rw [abs_lt] at hs ht
    have h := hS.sum_mem (t := Finset.univ) (w := ![1 / 3 - s - t, 1 / 3 + s, 1 / 3 + t])
      (z := ![a, x, y]) (fun k _ => by fin_cases k <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring) (fun k _ => by fin_cases k <;> simpa)
    simpa [Fin.sum_univ_three] using h
  have hne : d ≠ 0 := by
    intro h0
    obtain ⟨α, β, hαβ, hrel⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • e₁ + β • e₂ = 0 := by
      by_cases h1 : e₁ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1]⟩
      · obtain ⟨s, hs⟩ := exists_smul_of_planeCross_eq_zero h1 (hd ▸ h0)
        exact ⟨s, -1, Or.inr (by simp), by rw [hs]; module⟩
    set ε : ℝ := 1 / (7 * (1 + |α| + |β|))
    have hε : 0 < ε := by positivity
    have hden : ε * (7 * (1 + |α| + |β|)) = 1 := by
      simp only [ε]
      field_simp
    have hsm : |ε * α| < 1 / 6 ∧ |ε * β| < 1 / 6 := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      constructor <;> nlinarith [mul_nonneg hε.le (abs_nonneg α), mul_nonneg hε.le (abs_nonneg β)]
    have heq := hA (hin _ _ hsm.1 hsm.2) (hin 0 0 (by norm_num) (by norm_num)) (by
      rw [affineMap_combination A (by ring), affineMap_combination A (by ring)]
      have h : (ε * α) • (A x - A a) + (ε * β) • (A y - A a) = 0 := by
        rw [mul_smul, mul_smul, ← smul_add, hrel, smul_zero]
      linear_combination (norm := module) h)
    have hsum : ∑ k, ![-(ε * α) - ε * β, ε * α, ε * β] k • ![a, x, y] k = 0 := by
      simp [Fin.sum_univ_three]
      linear_combination (norm := module) heq
    have hz := hv.eq_zero_of_sum_eq_zero (s := Finset.univ)
      (by simp [Fin.sum_univ_three]; ring) hsum
    rcases hαβ with h | h
    · exact h (by simpa [hε.ne'] using hz 1 (Finset.mem_univ _))
    · exact h (by simpa [hε.ne'] using hz 2 (Finset.mem_univ _))
  refine ⟨hne, mem_interior_iff_mem_nhds.2 ?_⟩
  set m := A ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y)
  have hs : ∀ᶠ u in 𝓝 m, |planeCross (u - m) e₂ / d| < 1 / 6 :=
    (Continuous.tendsto' (by unfold planeCross; fun_prop) m 0 (by simp [planeCross])).eventually
      (gt_mem_nhds (by norm_num))
  have ht : ∀ᶠ u in 𝓝 m, |planeCross e₁ (u - m) / d| < 1 / 6 :=
    (Continuous.tendsto' (by unfold planeCross; fun_prop) m 0 (by simp [planeCross])).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hs, ht] with u hu1 hu2
  convert hAC (hin _ _ hu1 hu2) using 1
  have key : d • (u - m) = planeCross (u - m) e₂ • e₁ + planeCross e₁ (u - m) • e₂ := by
    rw [hd]
    refine Prod.ext ?_ ?_ <;> simp [planeCross] <;> ring
  rw [affineMap_combination A (by ring)]
  have hu : u - m =
      (planeCross (u - m) e₂ / d) • e₁ + (planeCross e₁ (u - m) / d) • e₂ := by
    rw [← inv_smul_smul₀ hne (u - m)]
    conv_lhs => rw [key]
    rw [inv_smul_smul₀ hne]
    simp only [smul_add, smul_smul, div_eq_inv_mul]
  have hm : m = (1 / 3 : ℝ) • A a + (1 / 3 : ℝ) • A x + (1 / 3 : ℝ) • A y :=
    affineMap_combination A (by norm_num) a x y
  linear_combination (norm := module) hu + hm

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- A polyhedron made of embedded convex pieces of the plane, with disjoint interiors, has
orientations of all regions if across a segment in exactly two of them the pieces lie on opposite
sides. -/
theorem exists_regionOrientation_of_convexPieces {ι : Type*} [Finite ι]
    {C : ι → Set (ℝ × ℝ)} {g : ι → ℝ × ℝ → E}
    (hC : ∀ i, IsCompactPolyhedron (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : ∀ i, (interior (C i)).Nonempty)
    (hg : ∀ i, IsPiecewiseAffineOn (g i) (C i)) (hinj : ∀ i, InjOn (g i) (C i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (g i '' interior (C i)) (g j '' C j))
    (hseam : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C i, ∀ u' ∈ C j, ∀ v' ∈ C j,
      g i u = g j u' → g i v = g j v' → u ≠ v →
      openSegment ℝ (g i u) (g i v) ⊆ g i '' C i ∩ g j '' C j →
      (∀ k, k ≠ i → k ≠ j → Disjoint (openSegment ℝ (g i u) (g i v)) (g k '' C k)) →
      (∀ c ∈ C i, 0 ≤ planeCross (v - u) (c - u)) →
        ∀ c ∈ C j, planeCross (v' - u') (c - u') ≤ 0) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = ⋃ i, g i '' C i ∧
      Nonempty T.RegionOrientation := by
  classical
  -- the charts
  set X : ι → Set E := fun i => g i '' C i
  set h : ι → E → ℝ × ℝ := fun i => Function.invFunOn (g i) (C i)
  have hgh : ∀ i, ∀ p ∈ X i, h i p ∈ C i ∧ g i (h i p) = p := fun i p hp =>
    ⟨Function.invFunOn_mem hp, Function.invFunOn_eq hp⟩
  have hhg : ∀ i, ∀ c ∈ C i, h i (g i c) = c := fun i => (hinj i).leftInvOn_invFunOn
  have hhinj : ∀ i, InjOn (h i) (X i) := fun i p hp q hq e => by
    rw [← (hgh i p hp).2, ← (hgh i q hq).2, e]
  have hK : ∀ i, ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = X i ∧
      ∀ r ∈ K.faces, ∃ A : E →ᴬ[ℝ] ℝ × ℝ, EqOn (h i) A (convexHull ℝ (r : Set E)) := fun i => by
    obtain ⟨K, hKf, hKs⟩ := Canon.GluingSpines.isCompactPolyhedron_image (hC i) (hg i)
    obtain ⟨K', hK'f, hsub, haff⟩ := Canon.exists_subdivision_affineOn (f := h i) hKf
      (by rw [hKs]; exact isPiecewiseAffineOn_invFunOn (hC i) (hg i) (hinj i))
    exact ⟨K', hK'f, hsub.space_eq.trans hKs, haff⟩
  choose K hKf hKs haff using hK
  obtain ⟨L, hL⟩ := Canon.exists_isSignClosed_convexHull (S := ⋃ i, (K i).faces)
    (finite_iUnion hKf)
  have hX : ∀ i, Canon.IsSignClosed L (X i) := fun i => by
    rw [← hKs i]
    exact Canon.IsSignClosed.biUnion fun r hr => hL r (mem_iUnion.2 ⟨i, hr⟩)
  have hUc : IsCompact (⋃ i, X i) :=
    isCompact_iUnion fun i => (Canon.GluingSpines.isCompact_of_isCompactPolyhedron
      (Canon.GluingSpines.isCompactPolyhedron_image (hC i) (hg i)))
  have hU : Canon.IsSignClosed L (⋃ i, X i) := fun p hp q hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, hX i p hi q hq⟩
  set T := Canon.signComplex L (⋃ i, X i)
  have hTf : T.faces.Finite := Canon.finite_faces_signComplex _ _
  have hTs : T.space = ⋃ i, X i := hU.space_signComplex hUc.isBounded
  refine ⟨T, hTf, hTs, ?_⟩
  -- a face inside a piece has an affine chart
  have hhull : ∀ f ∈ T.faces, ∀ i, (f : Set E) ⊆ X i → convexHull ℝ (f : Set E) ⊆ X i :=
    fun f hf i hfi => Canon.convexHull_subset_of_vertices (hX i) hf hfi
  have hchart : ∀ f ∈ T.faces, ∀ i, (f : Set E) ⊆ X i →
      ∃ A : E →ᵃ[ℝ] ℝ × ℝ, EqOn (h i) A (convexHull ℝ (f : Set E)) := fun f hf i hfi => by
    obtain ⟨t, ht, htop⟩ := Canon.exists_top_signComplex hf
    obtain ⟨r, hr, htr⟩ := mem_space_iff.1 ((hKs i).symm ▸ hfi ht : t ∈ (K i).space)
    obtain ⟨A, hA⟩ := haff i r hr
    exact ⟨(A : E →ᵃ[ℝ] ℝ × ℝ), hA.mono fun z hz =>
      hL r (mem_iUnion.2 ⟨i, hr⟩) t htr z (htop z hz)⟩
  have himg : ∀ a x y : E, Finset.univ.image ![a, x, y] = ({a, x, y} : Finset E) := fun a x y => by
    ext z; simp [Fin.exists_fin_succ, eq_comm]
  have hind : ∀ v : Fin 3 → E, T.IsOrderedFace v → AffineIndependent ℝ v := fun v hv => by
    let e : Fin 3 ↪ ↥(Finset.univ.image v) :=
      ⟨fun k => ⟨v k, Finset.mem_image_of_mem v (Finset.mem_univ k)⟩,
        fun k l e => hv.1 (congrArg Subtype.val e)⟩
    exact ((T.indep hv.2).comp_embedding e :)
  have heta : ∀ v : Fin 3 → E, v = ![v 0, v 1, v 2] := fun v => by
    funext k; fin_cases k <;> rfl
  have htri : ∀ i (v : Fin 3 → E), T.IsOrderedFace v → (∀ k, v k ∈ X i) →
      signedArea (h i ∘ v) ≠ 0 ∧ ∃ m ∈ convexHull ℝ ((Finset.univ.image v : Finset E) : Set E),
        h i m ∈ interior (C i) := by
    intro i v hv hvi
    have hf : ((Finset.univ.image v : Finset E) : Set E) ⊆ X i := by
      simpa [Set.range_subset_iff] using hvi
    obtain ⟨A, hA⟩ := hchart _ hv.2 i hf
    have hsub := hhull _ hv.2 i hf
    have hmem : ∀ k, v k ∈ convexHull ℝ ((Finset.univ.image v : Finset E) : Set E) := fun k =>
      subset_convexHull ℝ _ (by simp)
    obtain ⟨h1, h2⟩ := signedArea_ne_zero_and_centre_mem_interior
      ((heta v) ▸ hind v hv) A (convex_convexHull ℝ _) (hmem 0) (hmem 1) (hmem 2)
      (hA.injOn_iff.1 ((hhinj i).mono hsub)) (fun z hz => hA hz ▸ (hgh i z (hsub hz)).1)
    refine ⟨?_, _, ?_, (hA ?_).symm ▸ h2⟩
    · rwa [← hA (hmem 0), ← hA (hmem 1), ← hA (hmem 2)] at h1
    all_goals
      have h := (convex_convexHull ℝ ((Finset.univ.image v : Finset E) : Set E)).sum_mem
        (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (z := v) (fun _ _ => by norm_num)
        (by simp) fun k _ => hmem k
      simpa [Fin.sum_univ_three] using h
  have huniq : ∀ i j (v : Fin 3 → E), T.IsOrderedFace v → (∀ k, v k ∈ X i) → (∀ k, v k ∈ X j) →
      i = j := fun i j v hv hi hj => by
    obtain ⟨-, m, hm, hmi⟩ := htri i v hv hi
    by_contra hne
    have hmX := hhull _ hv.2 i (by simpa [Set.range_subset_iff] using hi) hm
    exact (hdisj i j hne).le_bot ⟨⟨h i m, hmi, (hgh i m hmX).2⟩,
      hhull _ hv.2 j (by simpa [Set.range_subset_iff] using hj) hm⟩
  have hown : ∀ v : Fin 3 → E, T.IsOrderedFace v → ∃ i, ∀ k, v k ∈ X i := fun v hv => by
    obtain ⟨t, ht, htop⟩ := Canon.exists_top_signComplex hv.2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hv.2.2.1 t ht).1
    exact ⟨i, fun k => hX i t hi _ (htop _ (subset_convexHull ℝ _ (by simp)))⟩
  let f : (Fin 3 → E) → ℤ := fun v =>
    if hv : T.IsOrderedFace v then unitSign (signedArea (h (hown v hv).choose ∘ v)) else 0
  have hval : ∀ i v, T.IsOrderedFace v → (∀ k, v k ∈ X i) →
      f v = unitSign (signedArea (h i ∘ v)) := fun i v hv hi => by
    simp only [f, dif_pos hv, huniq _ i v hv (hown v hv).choose_spec hi]
  -- the triangles of a piece at an edge reach to every side that the piece has
  have hside : ∀ k (x y : E), x ≠ y → ({x, y} : Finset E) ∈ T.faces → x ∈ X k → y ∈ X k →
      ∀ c ∈ C k, ∀ σ : ℝ, 0 < σ * planeCross (h k y - h k x) (c - h k x) →
      ∃ z, T.IsOrderedFace ![z, x, y] ∧ z ∈ X k ∧
        0 < σ * planeCross (h k y - h k x) (h k z - h k x) := by
    intro k x y hxy he hxk hyk c hc σ hpos
    set P : ℝ × ℝ → ℝ := fun p => σ * planeCross (h k y - h k x) (p - h k x)
    set m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hek : (({x, y} : Finset E) : Set E) ⊆ X k := by
      simp [insert_subset_iff, hxk, hyk]
    have hmo : m ∈ openFace ({x, y} : Finset E) :=
      ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by norm_num [Finset.sum_pair hxy],
        by rw [Finset.sum_pair hxy]⟩
    have hmX : m ∈ X k := hhull _ he k hek (Canon.openFace_subset_convexHull _ hmo)
    have hPm : P (h k m) = 0 := by
      obtain ⟨A, hA⟩ := hchart _ he k hek
      have hm : h k m = (1 / 2 : ℝ) • h k x + (1 / 2 : ℝ) • h k y := by
        have hc := affineMap_combination A (p := 1 / 2) (q := 1 / 2) (r := 0) (by norm_num) x y x
        simp only [zero_smul, add_zero] at hc
        rw [hA (Canon.openFace_subset_convexHull _ hmo), hc, ← hA (subset_convexHull ℝ _ (by simp)),
          ← hA (subset_convexHull ℝ _ (by simp))]
      simp only [P, hm, planeCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    obtain ⟨U, hUo, hmU, hstar⟩ := Canon.exists_star_nhds hTf he hmo
    have hpath : Tendsto (fun s : ℝ => h k m + s • (c - h k m)) (𝓝[>] 0) (𝓝[C k] h k m) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((Continuous.tendsto' (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact (hconv k).add_smul_sub_mem (hgh k m hmX).1 hc ⟨hs.1.le, hs.2.le⟩
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), g k (h k m + s • (c - h k m)) ∈ U :=
      (((hg k).1 _ (hgh k m hmX).1).tendsto.comp hpath).eventually
        (hUo.mem_nhds ((hgh k m hmX).2.symm ▸ hmU))
    obtain ⟨s, hsU, hs0, hs1⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    set p := h k m + s • (c - h k m)
    have hp : p ∈ C k := (hconv k).add_smul_sub_mem (hgh k m hmX).1 hc ⟨hs0.le, hs1.le⟩
    have hPp : P p = (1 - s) * P (h k m) + s * P c := by
      simp [P, p, planeCross]
      ring
    have hPp0 : 0 < P p := by
      rw [hPp, hPm, mul_zero, zero_add]
      exact mul_pos hs0 hpos
    obtain ⟨r, hr, hxyr, hqr⟩ := hstar (g k p)
      ⟨hTs.symm ▸ mem_iUnion.2 ⟨k, p, hp, rfl⟩, hsU⟩
    have hrk : (r : Set E) ⊆ X k := (subset_convexHull ℝ _).trans
      (Canon.convexHull_subset_of_openFace_inter (hX k) hr ⟨_, hqr, p, hp, rfl⟩)
    obtain ⟨A, hA⟩ := hchart r hr k hrk
    obtain ⟨z, hz, hPz⟩ : ∃ z ∈ r, 0 < P (h k z) := by
      by_contra! hcon
      have hle : convexHull ℝ (r : Set E) ⊆ {z | P (A z) ≤ 0} := by
        refine convexHull_min (fun z hz => ?_) ?_
        · show P (A z) ≤ 0
          rw [← hA (subset_convexHull ℝ _ hz)]
          exact hcon z hz
        · intro u hu v hv α β hα hβ hαβ
          have e := affineMap_combination A (p := α) (q := β) (r := 0) (by linarith) u v u
          simp only [zero_smul, add_zero] at e
          have : P (A (α • u + β • v)) = α * P (A u) + β * P (A v) := by
            rw [e, show β = 1 - α by linarith]
            simp [P, planeCross]
            ring
          change P (A (α • u + β • v)) ≤ 0
          rw [this]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hu)
            (mul_nonpos_of_nonneg_of_nonpos hβ hv)
      have hq := Canon.openFace_subset_convexHull _ hqr
      have hle' : P (h k (g k p)) ≤ 0 := (hA hq).symm ▸ hle hq
      rw [hhg k p hp] at hle'
      exact hle'.not_gt hPp0
    have hzx : z ≠ x := fun e => by
      rw [e] at hPz
      simp only [P, planeCross, sub_self, Prod.fst_zero, Prod.snd_zero, mul_zero] at hPz
      exact lt_irrefl _ hPz
    have hzy : z ≠ y := fun e => by
      rw [e] at hPz
      simp only [P, planeCross, mul_comm (h k y - h k x).1, sub_self, mul_zero] at hPz
      exact lt_irrefl _ hPz
    refine ⟨z, ⟨fun p q e => ?_, himg z x y ▸ T.down_closed hr ?_ (Finset.insert_nonempty _ _)⟩,
      hrk hz, hPz⟩
    · fin_cases p <;> fin_cases q <;>
        simp [hzx, hzy, hxy, hzx.symm, hzy.symm, hxy.symm] at e ⊢
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hz, hxyr (by simp), hxyr (by simp)⟩
  refine ⟨{
    toFun := f
    toFun_eq_zero := fun v hv => dif_neg hv
    toFun_eq_one_or := fun v hv => by simp only [f, dif_pos hv]; exact unitSign_eq_one_or _
    toFun_comp_perm := fun v π => ?_
    opposite := fun a b x y hab hns ha hb => ?_ }⟩
  · have hiff : T.IsOrderedFace (v ∘ π) ↔ T.IsOrderedFace v := by
      rw [IsOrderedFace, IsOrderedFace, ← Finset.image_image]
      simp [Function.Injective.of_comp_iff' v π.bijective,
        Finset.image_univ_of_surjective π.surjective]
    by_cases hv : T.IsOrderedFace v
    · obtain ⟨i, hi⟩ := hown v hv
      rw [hval i _ (hiff.2 hv) (fun k => hi _), hval i v hv hi, ← Function.comp_assoc,
        signedArea_comp_perm, unitSign_mul (htri i v hv hi).1]
    · simp only [f, dif_neg hv, dif_neg (hiff.not.2 hv), mul_zero]
  obtain ⟨i, hi⟩ := hown _ ha
  obtain ⟨j, hj⟩ := hown _ hb
  have hxy : x ≠ y := fun e => absurd (ha.1 (a₁ := 1) (a₂ := 2) e) (by decide)
  have hax : a ≠ x := fun e => absurd (ha.1 (a₁ := 0) (a₂ := 1) e) (by decide)
  have hay : a ≠ y := fun e => absurd (ha.1 (a₁ := 0) (a₂ := 2) e) (by decide)
  have hbx : b ≠ x := fun e => absurd (hb.1 (a₁ := 0) (a₂ := 1) e) (by decide)
  have hby : b ≠ y := fun e => absurd (hb.1 (a₁ := 0) (a₂ := 2) e) (by decide)
  have hfa : ({a, x, y} : Finset E) ∈ T.faces := himg a x y ▸ ha.2
  have hfb : ({b, x, y} : Finset E) ∈ T.faces := himg b x y ▸ hb.2
  have he : ({x, y} : Finset E) ∈ T.faces :=
    T.down_closed hfa (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
  have hcomp : ∀ k z, h k ∘ ![z, x, y] = ![h k z, h k x, h k y] := fun k z => by
    funext l; fin_cases l <;> rfl
  rw [hval i _ ha hi, hval j _ hb hj, hcomp, hcomp]
  have hA0 := (htri i _ ha hi).1
  have hB0 := (htri j _ hb hj).1
  rw [hcomp] at hA0 hB0
  set dA := signedArea ![h i a, h i x, h i y] with hdA
  set dB := signedArea ![h j b, h j x, h j y] with hdB
  suffices h0 : dA * dB < 0 by
    rcases mul_neg_iff.1 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [unitSign, h1, h2, h1.not_gt, h2.not_gt]
  by_cases hij : i = j
  · -- two triangles of one piece on one side would overlap
    subst hij
    by_contra hle
    have hpos : 0 < dB / dA := by
      rcases hA0.lt_or_gt with h1 | h1 <;> rcases hB0.lt_or_gt with h2 | h2
      · exact div_pos_of_neg_of_neg h2 h1
      · exact absurd (mul_neg_of_neg_of_pos h1 h2) hle
      · exact absurd (mul_neg_of_pos_of_neg h1 h2) hle
      · exact div_pos h2 h1
    set μ := signedArea ![h i a, h i b, h i y] / dA
    set ν := signedArea ![h i a, h i x, h i b] / dA
    have hsum : dB / dA + μ + ν = 1 := by
      simp only [μ, ν, ← add_div]
      rw [div_eq_one_iff_eq hA0]
      simp [dA, dB, signedArea, planeCross]
      ring
    have hb' : h i b = (dB / dA) • h i a + μ • h i x + ν • h i y := by
      have key : dA • h i b = dB • h i a + signedArea ![h i a, h i b, h i y] • h i x +
          signedArea ![h i a, h i x, h i b] • h i y := by
        refine Prod.ext ?_ ?_ <;> simp [dA, dB, signedArea, planeCross] <;> ring
      rw [← inv_smul_smul₀ hA0 (h i b), key]
      simp only [μ, ν, smul_add, smul_smul, div_eq_inv_mul]
    set s : ℝ := 1 / (4 * (1 + |μ| + |ν|))
    have hs0 : 0 < s := by positivity
    have hs : s * (4 * (1 + |μ| + |ν|)) = 1 := by
      simp only [s]
      field_simp
    have hwx : 0 < (1 - s) / 2 + s * μ := by
      nlinarith [neg_abs_le μ, mul_nonneg hs0.le (abs_nonneg ν)]
    have hwy : 0 < (1 - s) / 2 + s * ν := by
      nlinarith [neg_abs_le ν, mul_nonneg hs0.le (abs_nonneg μ)]
    have hopen : ∀ z, z ≠ x → z ≠ y → ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r → p + q + r = 1 →
        p • z + q • x + r • y ∈ openFace ({z, x, y} : Finset E) := fun z hzx hzy p q r hp hq hr e =>
      ⟨fun w => if w = z then p else if w = x then q else r,
        fun w _ => by beta_reduce; split_ifs <;> assumption,
        by simp [Finset.sum_insert, hzx, hzy, hxy, hzx.symm, hzy.symm, hxy.symm]; linarith,
        by simp [Finset.sum_insert, hzx, hzy, hxy, hzx.symm, hzy.symm, hxy.symm, add_assoc]⟩
    have hsub : ∀ z, z ∈ X i → (({z, x, y} : Finset E) : Set E) ⊆ X i := fun z hz => by
      simp [insert_subset_iff, hz, show x ∈ X i from hi 1, show y ∈ X i from hi 2]
    have hcomb : ∀ z, z ∈ X i → ({z, x, y} : Finset E) ∈ T.faces → ∀ p q r : ℝ, p + q + r = 1 →
        p • z + q • x + r • y ∈ convexHull ℝ (({z, x, y} : Finset E) : Set E) →
        h i (p • z + q • x + r • y) = p • h i z + q • h i x + r • h i y := by
      intro z hz hf p q r e hm
      obtain ⟨A, hA⟩ := hchart _ hf i (hsub z hz)
      rw [hA hm, affineMap_combination A e, ← hA (subset_convexHull ℝ _ (by simp)),
        ← hA (subset_convexHull ℝ _ (by simp)), ← hA (subset_convexHull ℝ _ (by simp))]
    have hqb := hopen b hbx hby s ((1 - s) / 2) ((1 - s) / 2) hs0
      (by nlinarith [abs_nonneg μ, abs_nonneg ν]) (by nlinarith [abs_nonneg μ, abs_nonneg ν])
      (by ring)
    have hqa := hopen a hax hay (s * (dB / dA)) _ _ (mul_pos hs0 hpos) hwx hwy
      (by linear_combination s * hsum)
    have hqb' := Canon.openFace_subset_convexHull _ hqb
    have hqa' := Canon.openFace_subset_convexHull _ hqa
    have heq := hhinj i (hhull _ hfb i (hsub b (hj 0)) hqb') (hhull _ hfa i (hsub a (hi 0)) hqa') (by
      rw [hcomb b (hj 0) hfb _ _ _ (by ring) hqb',
        hcomb a (hi 0) hfa _ _ _ (by linear_combination s * hsum) hqa', hb']
      module)
    have hmem : a ∈ ({b, x, y} : Finset E) :=
      Canon.face_eq_of_mem_openFace hfa hfb hqa (heq ▸ hqb) ▸ Finset.mem_insert_self _ _
    simp [hab, hax, hay] at hmem
  -- an edge of two pieces
  have hxi : x ∈ X i := hi 1
  have hyi : y ∈ X i := hi 2
  have hxj : x ∈ X j := hj 1
  have hyj : y ∈ X j := hj 2
  have hza : ∀ z, T.IsOrderedFace ![z, x, y] → z = a ∨ z = b := by
    intro z hz
    by_contra! hzab
    obtain ⟨hzx, hzy⟩ : z ≠ x ∧ z ≠ y :=
      ⟨fun e => absurd (hz.1 (a₁ := 0) (a₂ := 1) e) (by decide),
        fun e => absurd (hz.1 (a₁ := 0) (a₂ := 2) e) (by decide)⟩
    refine hns ⟨hxy, ?_⟩
    have hsub : ↑({{z, x, y}, {a, x, y}, {b, x, y}} : Finset (Finset E)) ⊆
        {t | t ∈ T.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t} := by
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨himg z x y ▸ hz.2, by simp [hzx, hzy, hxy], by simp, by simp⟩
      · exact ⟨hfa, by simp [hax, hay, hxy], by simp, by simp⟩
      · exact ⟨hfb, by simp [hbx, hby, hxy], by simp, by simp⟩
    refine le_trans ?_ (Set.encard_le_encard hsub)
    have hne : ∀ p q : E, p ≠ q → p ≠ x → p ≠ y → ({p, x, y} : Finset E) ≠ {q, x, y} :=
      fun p q h1 h2 h3 e => by
        have := e ▸ Finset.mem_insert_self p _
        simp [h1, h2, h3] at this
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_insert_of_notMem
      (by simp [hne z a hzab.1 hzx hzy, hne z b hzab.2 hzx hzy]),
      Finset.card_pair (hne a b hab hax hay)]
    rfl
  have hPa : dA = planeCross (h i y - h i x) (h i a - h i x) := signedArea_cons _ _ _
  have hPb : dB = planeCross (h j y - h j x) (h j b - h j x) := signedArea_cons _ _ _
  -- no third piece contains the edge
  have hthird : ∀ k, k ≠ i → k ≠ j → Disjoint (openSegment ℝ x y) (X k) := by
    refine fun k hki hkj => disjoint_left.2 fun p hp hpk => ?_
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
    have hpo : u • x + v • y ∈ openFace ({x, y} : Finset E) :=
      ⟨fun w => if w = x then u else v, fun w _ => by beta_reduce; split_ifs <;> assumption,
        by simp [Finset.sum_pair hxy, hxy.symm, huv], by simp [Finset.sum_pair hxy, hxy.symm]⟩
    have hsub := Canon.convexHull_subset_of_openFace_inter (hX k) he ⟨_, hpo, hpk⟩
    have hxk : x ∈ X k := hsub (subset_convexHull ℝ _ (by simp))
    have hyk : y ∈ X k := hsub (subset_convexHull ℝ _ (by simp))
    have hne : h k x ≠ h k y := fun e => hxy (hhinj k hxk hyk e)
    obtain ⟨c, hc, hcl⟩ := exists_notMem_planeLine isOpen_interior (hint k) hne
    obtain ⟨z, hz, hzk, -⟩ := hside k x y hxy he hxk hyk c (interior_subset hc)
      (planeCross (h k y - h k x) (c - h k x)) (mul_self_pos.2 hcl)
    have hall : ∀ l, ![z, x, y] l ∈ X k := fun l => by fin_cases l <;> assumption
    rcases hza z hz with rfl | rfl
    · exact hki (huniq k i _ hz hall hi)
    · exact hkj (huniq k j _ hz hall hj)
  -- each piece lies on the side of its triangle
  have honly : ∀ c ∈ C i, 0 ≤ dA * planeCross (h i y - h i x) (c - h i x) := by
    intro c hc
    by_contra! hlt
    obtain ⟨z, hz, hzi, hzs⟩ := hside i x y hxy he hxi hyi c hc (-dA) (by linarith)
    rcases hza z hz with rfl | rfl
    · rw [← hPa] at hzs
      nlinarith [mul_self_nonneg dA]
    · exact hij (huniq i j _ hb (fun l => by fin_cases l <;> assumption) hj)
  have hseg : openSegment ℝ x y ⊆ X i ∩ X j := fun p hp =>
    have hp' : p ∈ convexHull ℝ (({x, y} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair]
      exact openSegment_subset_segment ℝ x y hp
    ⟨hhull _ he i (by simp [insert_subset_iff, hxi, hyi]) hp',
      hhull _ he j (by simp [insert_subset_iff, hxj, hyj]) hp'⟩
  obtain ⟨hxi', gxi⟩ := hgh i x hxi
  obtain ⟨hyi', gyi⟩ := hgh i y hyi
  obtain ⟨hxj', gxj⟩ := hgh j x hxj
  obtain ⟨hyj', gyj⟩ := hgh j y hyj
  have hbC : h j b ∈ C j := (hgh j b (hj 0)).1
  have hne : h i x ≠ h i y := fun e => hxy (hhinj i hxi hyi e)
  rcases hA0.lt_or_gt with hneg | hpos
  · have := hseam i j hij _ hyi' _ hxi' _ hyj' _ hxj' (gyi.trans gyj.symm) (gxi.trans gxj.symm)
      hne.symm (by rw [gxi, gyi, openSegment_symm]; exact hseg)
      (fun k hki hkj => by rw [gxi, gyi, openSegment_symm]; exact hthird k hki hkj)
      (fun c hc => by
        have h1 := honly c hc
        have h2 : planeCross (h i x - h i y) (c - h i y) =
            -planeCross (h i y - h i x) (c - h i x) := by simp [planeCross]; ring
        rw [h2]
        nlinarith)
      (h j b) hbC
    have h2 : planeCross (h j x - h j y) (h j b - h j y) = -dB := by
      rw [hPb]; simp [planeCross]; ring
    rw [h2] at this
    exact mul_neg_of_neg_of_pos hneg (lt_of_le_of_ne (by linarith) hB0.symm)
  · have := hseam i j hij _ hxi' _ hyi' _ hxj' _ hyj' (gxi.trans gxj.symm) (gyi.trans gyj.symm)
      hne (by rw [gxi, gyi]; exact hseg)
      (fun k hki hkj => by rw [gxi, gyi]; exact hthird k hki hkj)
      (fun c hc => by
        have h1 := honly c hc
        exact nonneg_of_mul_nonneg_right (by linarith) hpos)
      (h j b) hbC
    rw [← hPb] at this
    exact mul_neg_of_pos_of_neg hpos (lt_of_le_of_ne this hB0)

end HandleCalculus.Shadow
