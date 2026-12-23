/-
Finite complexes whose space is a surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finite complexes whose space is a surface

If the space of a finite complex is a topological surface, possibly with boundary, then every
simplex lies in a triangle, every edge in at most two triangles, and the triangles at a vertex
are joined across the edges at it.  All of this comes from invariance of domain: a map of an open
set of the plane into the space that is continuous and injective has neighbourhoods as images.

## Main results

* `NormalSurfaces.Conjugacy.exists_isOpen_subset_image`: invariance of domain in the space.
* `NormalSurfaces.Conjugacy.card_le_three`, `exists_triangle_superset`: the simplices.
* `NormalSurfaces.Conjugacy.degree_le_two`: the edges.
* `NormalSurfaces.Conjugacy.reflTransGen_adj_star`: the vertices.
-/

open Set Filter Metric Topology Module Canon Canon.TriangleSurface

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

/-- Near a point of a surface, a chart as a map of the surrounding space to the plane with values
in the closed right half-plane, and its inverse. -/
theorem exists_planeChart (hM : TopManifold.IsTopologicalManifold 2 K.space) {x : E}
    (hx : x ∈ K.space) :
    ∃ (O : Set E) (F : E → ℂ) (G : ℂ → E) (N : Set ℂ), IsOpen O ∧ x ∈ O ∧ IsOpen N ∧
      ContinuousOn F (K.space ∩ O) ∧ (∀ y ∈ K.space ∩ O, G (F y) = y) ∧
      F '' (K.space ∩ O) = N ∩ {z | 0 ≤ z.re} ∧ ContinuousOn G (N ∩ {z | 0 ≤ z.re}) := by
  classical
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart (⟨x, hx⟩ : K.space)
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 Φ.open_source
  obtain ⟨N₀, hN₀, hN₀t⟩ := isOpen_induced_iff.1 Φ.open_target
  let ψ := Complex.orthonormalBasisOneI.repr
  have hψ : ∀ z : ℂ, (ψ z) 0 = z.re := fun z => by
    simp [ψ, Complex.orthonormalBasisOneI_repr_apply]
  let F : E → ℂ := fun y => if h : y ∈ K.space then ψ.symm (Φ ⟨y, h⟩).1 else 0
  let G : ℂ → E := fun z =>
    if h : 0 ≤ z.re then (Φ.symm ⟨ψ z, (hψ z).symm ▸ h⟩).1 else 0
  have hsrc : ∀ y (h : y ∈ K.space), (⟨y, h⟩ : K.space) ∈ Φ.source ↔ y ∈ O :=
    fun y h => by rw [← hOs]; rfl
  have htgt : ∀ z (h : 0 ≤ (ψ z) 0),
      (⟨ψ z, h⟩ : EuclideanHalfSpace 2) ∈ Φ.target ↔ ψ z ∈ N₀ :=
    fun z h => by rw [← hN₀t]; rfl
  refine ⟨O, F, G, ψ ⁻¹' N₀, hO, hOs.superset hΦ, hN₀.preimage ψ.continuous, ?_,
    fun y hy => ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : (K.space ∩ O : Set E) => Φ ⟨p.1, p.2.1⟩ :=
      Φ.continuousOn.comp_continuous (by fun_prop) fun p => (hsrc _ _).2 p.2.2
    refine (ψ.symm.continuous.comp (continuous_subtype_val.comp hc)).congr fun p => ?_
    simp [F, p.2.1]
  · have h : 0 ≤ (F y).re := by
      rw [← hψ]
      simp only [F, dif_pos hy.1, LinearIsometryEquiv.apply_symm_apply]
      exact (Φ ⟨y, hy.1⟩).2
    simp only [G, dif_pos h]
    have he : (⟨ψ (F y), (hψ _).symm ▸ h⟩ : EuclideanHalfSpace 2) = Φ ⟨y, hy.1⟩ :=
      Subtype.ext (by simp [F, hy.1])
    rw [he, Φ.left_inv ((hsrc _ _).2 hy.2)]
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : 0 ≤ (F y).re := by
        rw [← hψ]
        simp only [F, dif_pos hy.1, LinearIsometryEquiv.apply_symm_apply]
        exact (Φ ⟨y, hy.1⟩).2
      refine ⟨?_, h⟩
      have := Φ.map_source ((hsrc _ hy.1).2 hy.2)
      rw [← hN₀t] at this
      simpa [F, hy.1] using this
    · rintro ⟨hzN, hz⟩
      have hzt := (htgt z ((hψ z).symm ▸ hz)).2 hzN
      refine ⟨_, ⟨(Φ.symm _).2, (hsrc _ _).1 (Φ.map_target hzt)⟩, ?_⟩
      simp [F, Φ.right_inv hzt]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : (ψ ⁻¹' N₀ ∩ {z | 0 ≤ z.re} : Set ℂ) =>
        Φ.symm ⟨ψ p.1, (hψ p.1).symm ▸ p.2.2⟩ :=
      Φ.continuousOn_symm.comp_continuous (by fun_prop) fun p => (htgt _ _).2 p.2.1
    refine (continuous_subtype_val.comp hc).congr fun p => ?_
    have h : (0 : ℝ) ≤ (p : ℂ).re := p.2.2
    simp [G, h]

/-- Every open set which meets a surface in the space holds the image of an open set of the plane
under a continuous injection. -/
theorem exists_plane_injection (hM : TopManifold.IsTopologicalManifold 2 K.space) {V : Set E}
    (hV : IsOpen V) (hne : (K.space ∩ V).Nonempty) :
    ∃ (W : Set ℂ) (G : ℂ → E), IsOpen W ∧ W.Nonempty ∧ ContinuousOn G W ∧ InjOn G W ∧
      MapsTo G W (K.space ∩ V) := by
  obtain ⟨x, hx, hxV⟩ := hne
  obtain ⟨O, F, G, N, -, hxO, hN, -, hGF, himg, hG⟩ := exists_planeChart hM hx
  have hFx : F x ∈ N ∩ {z | 0 ≤ z.re} := himg.subset ⟨x, ⟨hx, hxO⟩, rfl⟩
  obtain ⟨A, hA, hAe⟩ := continuousOn_iff'.1 hG V hV
  have hxA : F x ∈ A := (hAe.subset ⟨by rwa [mem_preimage, hGF x ⟨hx, hxO⟩], hFx⟩).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hA.inter hN) (F x) ⟨hxA, hFx.1⟩
  refine ⟨(A ∩ N) ∩ {z | 0 < z.re}, G, (hA.inter hN).inter
    (isOpen_lt continuous_const Complex.continuous_re), ⟨F x + ((ε / 2 : ℝ) : ℂ), hball ?_, ?_⟩,
    hG.mono fun z hz => ⟨hz.1.2, le_of_lt (show (0 : ℝ) < z.re from hz.2)⟩,
    fun a ha b hb h => ?_, fun z hz => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · show 0 < (F x + ((ε / 2 : ℝ) : ℂ)).re
    have : (0 : ℝ) ≤ (F x).re := hFx.2
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  · obtain ⟨y, hy, rfl⟩ := himg.superset ⟨ha.1.2, le_of_lt (show (0 : ℝ) < a.re from ha.2)⟩
    obtain ⟨y', hy', rfl⟩ := himg.superset ⟨hb.1.2, le_of_lt (show (0 : ℝ) < b.re from hb.2)⟩
    rw [hGF y hy, hGF y' hy'] at h
    rw [h]
  · have hzH : z ∈ N ∩ {z : ℂ | 0 ≤ z.re} := ⟨hz.1.2, le_of_lt (show (0 : ℝ) < z.re from hz.2)⟩
    obtain ⟨y, hy, hyz⟩ := himg.superset hzH
    exact ⟨(congrArg G hyz).symm.trans (hGF y hy) ▸ hy.1, (hAe.superset ⟨hz.1.1, hzH⟩).1⟩

/-- **Invariance of domain in a surface**: a continuous injection of an open set of the plane into
the space covers a neighbourhood of each of its values. -/
theorem exists_isOpen_subset_image (hM : TopManifold.IsTopologicalManifold 2 K.space) {W : Set ℂ}
    {π : ℂ → E} (hW : IsOpen W) (hπ : ContinuousOn π W) (hinj : InjOn π W)
    (hmaps : MapsTo π W K.space) {w : ℂ} (hw : w ∈ W) :
    ∃ V, IsOpen V ∧ π w ∈ V ∧ K.space ∩ V ⊆ π '' W := by
  obtain ⟨O, F, G, -, hO, hwO, -, hF, hGF, -, -⟩ := exists_planeChart hM (hmaps hw)
  have hW' : IsOpen (W ∩ π ⁻¹' O) := hπ.isOpen_inter_preimage hW hO
  have hm : MapsTo π (W ∩ π ⁻¹' O) (K.space ∩ O) := fun a ha => ⟨hmaps ha.1, ha.2⟩
  have hFinj : InjOn F (K.space ∩ O) := fun a ha b hb h => by rw [← hGF a ha, h, hGF b hb]
  have hopen : IsOpen ((F ∘ π) '' (W ∩ π ⁻¹' O)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW'
      (hF.comp (hπ.mono inter_subset_left) hm)
      (hFinj.comp (hinj.mono inter_subset_left) hm)
  obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 hF _ hopen
  refine ⟨V ∩ O, hV.inter hO, ⟨(hVe.subset ⟨mem_image_of_mem (F ∘ π) ⟨hw, hwO⟩,
    hmaps hw, hwO⟩).1, hwO⟩, fun z hz => ?_⟩
  obtain ⟨⟨a, ha, he⟩, -⟩ := hVe.superset ⟨hz.2.1, hz.1, hz.2.2⟩
  exact ⟨a, ha.1, hFinj (hm ha) ⟨hz.1, hz.2.2⟩ he⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The simplices of a surface have at most three vertices. -/
theorem card_le_three (hM : TopManifold.IsTopologicalManifold 2 K.space) {s : Finset E}
    (hs : s ∈ K.faces) : s.card ≤ 3 := by
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
    ⟨s.card - 1, by have := (K.nonempty_of_mem_faces hs).card_pos; omega⟩
  obtain ⟨π, hπ, Ω, hΩ, hΩs⟩ := exists_openFace_param (K.indep hs) hm
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
  obtain ⟨O, F, G, -, hO, hxO, -, hF, hGF, -, -⟩ :=
    exists_planeChart hM (openFace_subset_space hs hx)
  obtain ⟨z, hz, hzx⟩ := hΩs.superset hx
  have hmaps : MapsTo π (Ω ∩ π ⁻¹' O) (K.space ∩ O) := fun a ha =>
    ⟨openFace_subset_space hs (hΩs.subset ⟨a, ha.1, rfl⟩), ha.2⟩
  have := Brouwer.finrank_le_of_continuousOn_injOn (hΩ.inter (hO.preimage π.continuous))
    ⟨z, hz, by rwa [mem_preimage, hzx]⟩ (hF.comp π.continuous.continuousOn hmaps)
    fun a ha b hb h => hπ (by rw [← hGF _ (hmaps ha), show F (π a) = F (π b) from h,
      hGF _ (hmaps hb)])
  rw [finrank_fin_fun, Complex.finrank_real_complex] at this
  omega

/-- The simplices of a surface lie in triangles. -/
theorem exists_triangle_superset (hK : K.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ topFaces hK 2, s ⊆ t := by
  obtain ⟨t, ht, hst⟩ := exists_facet_superset hK hs
  refine ⟨t, (mem_topFaces hK).2 ⟨ht.1, ?_⟩, hst⟩
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht.1)
  obtain ⟨V, hV, hyV, hVt⟩ := exists_star_nhds hK ht.1 hy
  obtain ⟨W, G, hW, hne, hG, hGi, hGm⟩ :=
    exists_plane_injection hM hV ⟨y, openFace_subset_space ht.1 hy, hyV⟩
  obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 :=
    ⟨t.card - 1, by have := (K.nonempty_of_mem_faces ht.1).card_pos; omega⟩
  obtain ⟨π, hπ, Ω, -, hΩt⟩ := exists_openFace_param (K.indep ht.1) hm
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  have hrange : ∀ a ∈ W, π (r (G a)) = G a := fun a ha => by
    obtain ⟨u, hu, htu, hGu⟩ := hVt _ (hGm ha)
    rw [← ht.2 hu htu] at hGu
    obtain ⟨b, -, hb⟩ := hΩt.superset hGu
    rw [← hb, hr]
  have := Brouwer.finrank_le_of_continuousOn_injOn hW hne (r.continuous.comp_continuousOn hG)
    fun a ha b hb h => hGi ha hb (by rw [← hrange a ha, show r (G a) = r (G b) from h, hrange b hb])
  rw [Complex.finrank_real_complex, finrank_fin_fun] at this
  have := card_le_three hM ht.1
  omega

variable [DecidableEq E]

omit [FiniteDimensional ℝ E] in
/-- Two triangles at an edge give, around each point of the open edge, an open set of the plane
mapped continuously and injectively into their open faces. -/
theorem exists_hinge (hK : K.faces.Finite) {e t t' : Finset E} (ht : t ∈ topFaces hK 2)
    (ht' : t' ∈ topFaces hK 2) (hne : t ≠ t') (he2 : e.card = 2) (het : e ⊆ t) (het' : e ⊆ t')
    {x : E} (hx : x ∈ openFace e) :
    ∃ (W : Set ℂ) (π : ℂ → E) (w : ℂ), IsOpen W ∧ w ∈ W ∧ π w = x ∧ Continuous π ∧ InjOn π W ∧
      MapsTo π W (openFace e ∪ openFace t ∪ openFace t') := by
  obtain ⟨htf, -⟩ := (mem_topFaces hK).1 ht
  obtain ⟨htf', -⟩ := (mem_topFaces hK).1 ht'
  obtain ⟨a, hae, rfl⟩ := topFaces_eq_insert hK ht het he2
  obtain ⟨b, hbe, rfl⟩ := topFaces_eq_insert hK ht' het' he2
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
  have hef : ({p, q} : Finset E) ∈ K.faces :=
    K.down_closed htf (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hae hbe
  let π : ℂ → E := fun z =>
    z.re • p + (1 - z.re - |z.im|) • q + (max z.im 0) • a + (max (-z.im) 0) • b
  let W : Set ℂ := {z | 0 < z.re ∧ 0 < 1 - z.re - |z.im|}
  -- the weights of a point of the hinge
  let μ : ℂ → E → ℝ := fun z y =>
    if y = p then z.re else if y = q then 1 - z.re - |z.im| else |z.im|
  let f : ℂ → Finset E := fun z =>
    if z.im = 0 then {p, q} else if 0 < z.im then insert a {p, q} else insert b {p, q}
  have key : ∀ z ∈ W, f z ∈ K.faces ∧ (∀ y ∈ f z, 0 < μ z y) ∧ ∑ y ∈ f z, μ z y = 1 ∧
      ∑ y ∈ f z, μ z y • y = π z := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hb : b ∉ ({p, q} : Finset E) := by simp [hbe.1, hbe.2]
      simp only [f, h.ne, h.not_gt, if_false]
      refine ⟨htf', fun y hy => ?_, ?_, ?_⟩
      · simp only [μ]
        split_ifs
        exacts [hz.1, hz.2, by simpa using h.ne]
      · rw [Finset.sum_insert hb, Finset.sum_pair hpq]
        simp [μ, hbe.1, hbe.2, hpq.symm]
        ring
      · rw [Finset.sum_insert hb, Finset.sum_pair hpq]
        simp [μ, π, hbe.1, hbe.2, hpq.symm, max_eq_right h.le, abs_of_neg h,
          max_eq_left (neg_nonneg.2 h.le)]
        abel
    · simp only [f, h, if_true]
      refine ⟨hef, fun y hy => ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [μ, hpq.symm, hz.1, hz.2]
      · rw [Finset.sum_pair hpq]
        simp [μ, hpq.symm, h]
      · rw [Finset.sum_pair hpq]
        simp [μ, π, hpq.symm, h]
    · have ha : a ∉ ({p, q} : Finset E) := by simp [hae.1, hae.2]
      simp only [f, h.ne', h, if_false, if_true]
      refine ⟨htf, fun y hy => ?_, ?_, ?_⟩
      · simp only [μ]
        split_ifs
        exacts [hz.1, hz.2, by simpa using h.ne']
      · rw [Finset.sum_insert ha, Finset.sum_pair hpq]
        simp [μ, hae.1, hae.2, hpq.symm]
        ring
      · rw [Finset.sum_insert ha, Finset.sum_pair hpq]
        simp [μ, π, hae.1, hae.2, hpq.symm, max_eq_left h.le, abs_of_pos h,
          max_eq_right (neg_nonpos.2 h.le)]
        abel
  have hopen : ∀ z ∈ W, π z ∈ openFace (f z) := fun z hz =>
    ⟨μ z, (key z hz).2.1, (key z hz).2.2.1, (key z hz).2.2.2⟩
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  rw [Finset.sum_pair hpq] at hw1 hwx
  refine ⟨W, π, (w p : ℂ), ?_, ⟨by simpa using hw p (by simp), by
      simpa [sub_pos] using (show w p < 1 by linarith [hw q (by simp)])⟩, ?_, ?_,
    fun z hz z' hz' h => ?_, fun z hz => ?_⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const ((continuous_const.sub Complex.continuous_re).sub
        Complex.continuous_im.abs))
  · simp [π, ← hwx, eq_sub_of_add_eq' hw1]
  · fun_prop
  · have hf : f z = f z' :=
      face_eq_of_mem_openFace (key z hz).1 (key z' hz').1 (hopen z hz) (h ▸ hopen z' hz')
    have hp : ∀ y ∈ f z, μ z y = μ z' y := weights_unique (K.indep (key z hz).1)
      (by rw [(key z hz).2.2.1, hf, (key z' hz').2.2.1])
      (by rw [(key z hz).2.2.2, hf, (key z' hz').2.2.2, h])
    have hpf : p ∈ f z ∧ q ∈ f z := by
      constructor <;> simp only [f] <;> split_ifs <;> simp
    have hre : z.re = z'.re := by simpa [μ] using hp p hpf.1
    have habs : |z.im| = |z'.im| := by
      have := hp q hpf.2
      simp [μ, hpq.symm] at this
      linarith
    refine Complex.ext hre ((abs_eq_abs.1 habs).elim id fun hneg => ?_)
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · have h0' : 0 < z'.im := by linarith
      simp only [f, h0.ne, h0.not_gt, h0'.ne', h0', if_false, if_true] at hf
      exact absurd hf.symm hne
    · linarith
    · have h0' : z'.im < 0 := by linarith
      simp only [f, h0'.ne, h0'.not_gt, h0.ne', h0, if_false, if_true] at hf
      exact absurd hf hne
  · have := hopen z hz
    simp only [f] at this
    split_ifs at this
    exacts [Or.inl (Or.inl this), Or.inl (Or.inr this), Or.inr this]

omit [FiniteDimensional ℝ E] in
/-- An edge of a surface lies in at most two triangles. -/
theorem degree_le_two (hK : K.faces.Finite) (hM : TopManifold.IsTopologicalManifold 2 K.space)
    {T : Finset (Finset E)} (hT : T ⊆ topFaces hK 2) {e : Finset E} (he : e ∈ edges T) :
    degree T e ≤ 2 := by
  by_contra! hd
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 hd
  rw [Finset.mem_filter] at h₁ h₂ h₃
  obtain ⟨he2, -⟩ := mem_edges.1 he
  have hf₁ := (mem_topFaces hK).1 (hT h₁.1)
  have hef : e ∈ K.faces :=
    K.down_closed hf₁.1 h₁.2 (Finset.card_pos.1 (by omega))
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hef)
  obtain ⟨W, π, w, hW, hw, rfl, hπ, hinj, hmaps⟩ :=
    exists_hinge hK (hT h₁.1) (hT h₂.1) h12 he2 h₁.2 h₂.2 hx
  have hf₂ := (mem_topFaces hK).1 (hT h₂.1)
  obtain ⟨V, hV, hwV, hVsub⟩ := exists_isOpen_subset_image hM hW hπ.continuousOn hinj
    (fun z hz => (hmaps hz).elim (fun h => h.elim (fun h => openFace_subset_space hef h)
      fun h => openFace_subset_space hf₁.1 h) fun h => openFace_subset_space hf₂.1 h) hw
  have hf₃ := (mem_topFaces hK).1 (hT h₃.1)
  obtain ⟨y, hy, hyV⟩ := exists_mem_openFace_inter
    (convexHull_mono (Finset.coe_subset.2 h₃.2) (openFace_subset_convexHull e hx)) hV hwV
  obtain ⟨z, hz, hzy⟩ := hVsub ⟨openFace_subset_space hf₃.1 hy, hyV⟩
  rcases hmaps hz with (h | h) | h <;> rw [hzy] at h
  · have := congrArg Finset.card (face_eq_of_mem_openFace hef hf₃.1 h hy)
    omega
  · exact h13 (face_eq_of_mem_openFace hf₁.1 hf₃.1 h hy)
  · exact h23 (face_eq_of_mem_openFace hf₂.1 hf₃.1 h hy)

omit [FiniteDimensional ℝ E] in
/-- Triangles that cover a preconnected set, each meeting it, are joined to one another across
edges, if the set avoids the vertices and every edge whose open face it meets is allowed. -/
theorem reflTransGen_adj_of_isPreconnected {T : Finset (Finset E)}
    (hTK : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 3) {P : Finset E → Prop} {A : Set E}
    (hA : IsPreconnected A) (hcov : A ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E))
    (hmeet : ∀ t ∈ T, (A ∩ convexHull ℝ (t : Set E)).Nonempty)
    (hP : ∀ x ∈ A, ∀ f ∈ K.faces, x ∈ openFace f → 2 ≤ f.card ∧ (f.card = 2 → P f))
    {s t : Finset E} (hs : s ∈ T) (ht : t ∈ T) : Relation.ReflTransGen (Adj T P) s t := by
  classical
  by_contra hst
  let C₁ := T.filter fun u => Relation.ReflTransGen (Adj T P) s u
  let C₂ := T.filter fun u => ¬ Relation.ReflTransGen (Adj T P) s u
  have hclosed : ∀ C : Finset (Finset E), IsClosed (⋃ u ∈ C, convexHull ℝ (u : Set E)) := fun C =>
    C.finite_toSet.isClosed_biUnion fun u _ => u.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨x, hxA, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hA _ _ (hclosed C₁) (hclosed C₂)
    (fun y hy => by
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (hcov hy)
      by_cases h : Relation.ReflTransGen (Adj T P) s u
      exacts [Or.inl (mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hyu),
        Or.inr (mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hyu)])
    ((hmeet s hs).mono fun y hy =>
      ⟨hy.1, mem_biUnion (Finset.mem_filter.2 ⟨hs, Relation.ReflTransGen.refl⟩) hy.2⟩)
    ((hmeet t ht).mono fun y hy => ⟨hy.1, mem_biUnion (Finset.mem_filter.2 ⟨ht, hst⟩) hy.2⟩)
  obtain ⟨u₁, hu₁, hxu₁⟩ := mem_iUnion₂.1 hx₁
  obtain ⟨u₂, hu₂, hxu₂⟩ := mem_iUnion₂.1 hx₂
  simp only [C₁, C₂, Finset.mem_filter] at hu₁ hu₂
  obtain ⟨f, hfsub, hf, hxf⟩ := exists_mem_openFace hxu₁
  have hfK : f ∈ K.faces := K.down_closed (hTK u₁ hu₁.1).1 hfsub hf
  obtain ⟨h2, hfP⟩ := hP x hxA f hfK hxf
  have hf₂ : f ⊆ u₂ := face_subset_of_mem hfK (hTK u₂ hu₂.1).1 hxf hxu₂
  rcases (show f.card = 2 ∨ 3 ≤ f.card by omega) with h | h
  · exact hu₂.2 (hu₁.2.tail ⟨hu₁.1, hu₂.1, f, mem_edges.2 ⟨h, u₁, hu₁.1, hfsub⟩, hfP h,
      hfsub, hf₂⟩)
  · have h₁ := Finset.eq_of_subset_of_card_le hfsub (by rw [(hTK u₁ hu₁.1).2]; omega)
    have h₂ := Finset.eq_of_subset_of_card_le hf₂ (by rw [(hTK u₂ hu₂.1).2]; omega)
    exact hu₂.2 (h₂ ▸ h₁.symm ▸ hu₁.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A point of the closed right half plane has small half discs whose puncture is connected. -/
theorem exists_isPreconnected_punctured {w : ℂ} (hw : 0 ≤ w.re) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ IsPreconnected ((ball w r ∩ {z : ℂ | 0 ≤ z.re}) \ {w}) := by
  set H : Set ℂ := {z | 0 ≤ z.re}
  have h2 : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  rcases hw.eq_or_lt with h0 | h0
  · refine ⟨ε, hε, le_rfl, ((convex_ball w ε).inter
      (convex_halfSpace_re_gt 0)).isPreconnected.subset_closure ?_ ?_⟩
    · exact fun z hz => ⟨⟨hz.1, le_of_lt (show (0 : ℝ) < z.re from hz.2)⟩,
        fun h => (show (0 : ℝ) < z.re from hz.2).ne (by rw [mem_singleton_iff.1 h, h0])⟩
    · rintro z ⟨⟨hz, hzH⟩, -⟩
      refine mem_closure_iff.2 fun U hU hzU => ?_
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_ball) z ⟨hzU, hz⟩
      have hd : z + ((δ / 2 : ℝ) : ℂ) ∈ ball z δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      refine ⟨_, (hδU hd).1, (hδU hd).2, ?_⟩
      have : (0 : ℝ) ≤ z.re := hzH
      show (0 : ℝ) < (z + ((δ / 2 : ℝ) : ℂ)).re
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
  · refine ⟨min ε w.re, lt_min hε h0, min_le_left _ _, ?_⟩
    have heq : (ball w (min ε w.re) ∩ H) \ {w} =
        (fun p : ℝ × ℂ => w + p.1 • p.2) '' (Ioo 0 (min ε w.re) ×ˢ sphere 0 1) := by
      ext z
      constructor
      · rintro ⟨⟨hz, -⟩, hne⟩
        have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        refine ⟨(‖z - w‖, ‖z - w‖⁻¹ • (z - w)), ⟨⟨hpos, by
          simpa [mem_ball, dist_eq_norm] using hz⟩, ?_⟩, ?_⟩
        · simp [hpos.ne']
        · simp [hpos.ne']
      · rintro ⟨⟨c, u⟩, ⟨hc, hu⟩, rfl⟩
        have hu1 : ‖u‖ = 1 := by simpa using hu
        have hn : ‖c • u‖ = c := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hc.1.le]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
          exact hc.2
        · show (0 : ℝ) ≤ (w + c • u).re
          have := (Complex.abs_re_le_norm (c • u)).trans hn.le
          have := abs_le.1 this
          have hlt := hc.2.trans_le (min_le_right _ _)
          simp only [Complex.add_re]
          linarith [this.1]
        · intro h
          have h0' : ‖c • u‖ = 0 := by simpa using h
          exact hc.1.ne' (hn.symm.trans h0')
    rw [heq]
    exact (isPreconnected_Ioo.prod (isPreconnected_sphere h2 0 1)).image _ (by fun_prop)

/-- The triangles of a surface at a vertex are joined across the edges at it. -/
theorem reflTransGen_adj_star (hK : K.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) {v : E} {s t : Finset E}
    (hs : s ∈ topFaces hK 2) (hvs : v ∈ s) (ht : t ∈ topFaces hK 2) (hvt : v ∈ t) :
    Relation.ReflTransGen (Adj ((topFaces hK 2).filter (v ∈ ·)) (v ∈ ·)) s t := by
  have hv : {v} ∈ K.faces := K.down_closed ((mem_topFaces hK).1 hs).1
    (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v)
  have hvo : v ∈ openFace ({v} : Finset E) := by rw [openFace_singleton]; rfl
  obtain ⟨V, hV, hvV, hVstar⟩ := exists_star_nhds hK hv hvo
  obtain ⟨O, F, G, N, hO, hvO, hN, hF, hGF, himg, hG⟩ :=
    exists_planeChart hM (openFace_subset_space hv hvo)
  set H : Set ℂ := {z | 0 ≤ z.re}
  have hy₀ : F v ∈ N ∩ H := himg.subset ⟨v, ⟨openFace_subset_space hv hvo, hvO⟩, rfl⟩
  obtain ⟨A, hA, hAe⟩ := continuousOn_iff'.1 hG (V ∩ O) (hV.inter hO)
  have hGv := hGF v ⟨openFace_subset_space hv hvo, hvO⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hA.inter hN) (F v)
    ⟨(hAe.subset ⟨by rw [mem_preimage, hGv]; exact ⟨hvV, hvO⟩, hy₀⟩).1, hy₀.1⟩
  obtain ⟨r, hr, hrε, hpre⟩ := exists_isPreconnected_punctured hy₀.2 hε
  have hsub : (ball (F v) r ∩ H) \ {F v} ⊆ N ∩ H := fun z hz =>
    ⟨(hball (ball_subset_ball hrε hz.1.1)).2, hz.1.2⟩
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hF (ball (F v) r) isOpen_ball
  have hfaces : ∀ y ∈ G '' ((ball (F v) r ∩ H) \ {F v}),
      ∃ f ∈ K.faces, v ∈ f ∧ y ∈ openFace f ∧ f ≠ {v} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := himg.superset (hsub hz)
    have hV' := (hAe.superset ⟨(hball (ball_subset_ball hrε hz.1.1)).1, hsub hz⟩).1
    rw [mem_preimage, hGF y hy] at hV'
    rw [hGF y hy]
    obtain ⟨f, hf, hvf, hyf⟩ := hVstar y ⟨hy.1, hV'.1⟩
    refine ⟨f, hf, Finset.singleton_subset_iff.1 hvf, hyf, fun h => hz.2 ?_⟩
    rw [h, openFace_singleton, mem_singleton_iff] at hyf
    rw [hyf]
    rfl
  refine reflTransGen_adj_of_isPreconnected (K := K)
    (fun u hu => (mem_topFaces hK).1 (Finset.mem_filter.1 hu).1)
    (hpre.image G (hG.mono hsub)) (fun y hy => ?_) (fun u hu => ?_) (fun y hy f hf hyf => ?_)
    (Finset.mem_filter.2 ⟨hs, hvs⟩) (Finset.mem_filter.2 ⟨ht, hvt⟩)
  · obtain ⟨f, hf, hvf, hyf, -⟩ := hfaces y hy
    obtain ⟨u, hu, hfu⟩ := exists_triangle_superset hK hM hf
    exact mem_biUnion (Finset.mem_filter.2 ⟨hu, hfu hvf⟩)
      (convexHull_mono (Finset.coe_subset.2 hfu) (openFace_subset_convexHull f hyf))
  · obtain ⟨hu', hvu⟩ := Finset.mem_filter.1 hu
    have hvin : v ∈ U ∩ O := ⟨(hUe.subset ⟨mem_preimage.2 (mem_ball_self hr),
      openFace_subset_space hv hvo, hvO⟩).1, hvO⟩
    obtain ⟨y, hyu, hyU⟩ :=
      exists_mem_openFace_inter (subset_convexHull ℝ _ hvu) (hU.inter hO) hvin
    have hyK := openFace_subset_space ((mem_topFaces hK).1 hu').1 hyu
    refine ⟨y, ⟨F y, ⟨⟨(hUe.superset ⟨hyU.1, hyK, hyU.2⟩).1,
      (himg.subset ⟨y, ⟨hyK, hyU.2⟩, rfl⟩).2⟩, fun h => ?_⟩, hGF y ⟨hyK, hyU.2⟩⟩,
      openFace_subset_convexHull u hyu⟩
    have hyv : y = v := by rw [← hGF y ⟨hyK, hyU.2⟩, mem_singleton_iff.1 h, hGv]
    have := congrArg Finset.card (face_eq_of_mem_openFace ((mem_topFaces hK).1 hu').1 hv hyu
      (hyv ▸ hvo))
    rw [((mem_topFaces hK).1 hu').2, Finset.card_singleton] at this
    omega
  · obtain ⟨f', hf', hvf, hyf', hne⟩ := hfaces y hy
    obtain rfl := face_eq_of_mem_openFace hf hf' hyf hyf'
    refine ⟨?_, fun _ => hvf⟩
    by_contra! h
    exact hne (Finset.eq_singleton_iff_unique_mem.2
      ⟨hvf, fun u hu => Finset.card_le_one.1 (by omega) u hu v hvf⟩)

end NormalSurfaces.Conjugacy
