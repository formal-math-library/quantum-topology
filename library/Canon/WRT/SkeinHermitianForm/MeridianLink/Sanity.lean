/-
Tests and examples for systems of meridians as framed links.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.MeridianLink
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.SmallCircle
import Canon.Lemmas.Skein.SimpleSkein
import Canon.Lemmas.WRT.CliffordMeridianClass
import Canon.Lemmas.WRT.CliffordVectors
import Canon.WRT.SkeinHermitianForm.MeridianLink
import Canon.WRT.SkeinHermitianForm.Sanity

/-!
# Tests for `ComparisonTheorems.SkeinHermitianForm.IsMeridianLink`

* Every system of meridians on the Heegaard surface is a meridian link, with the framing zero; so
  meridian links are the framed links with the framing zero on such systems of curves.
* With any other framing they are none; directions and numbers of the components do not matter.
* The sphere has the empty link.
* On the Clifford torus the meridian of the first solid torus is one; all other torus curves, among
  them the longitude, are none.
* A small circle on a Heegaard torus, which bounds a disc but separates the torus, is none.
-/

namespace ComparisonTheorems.SkeinHermitianForm.MeridianLinkSanity

open scoped Manifold ContDiff
open Metric WRT Set

noncomputable section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **The surface frames its curves**: a link on the Heegaard surface whose components are a system
of meridians has exactly one framing with which it is a meridian link, the framing zero. -/
theorem existsUnique_framing (s : HeegaardSplitting oF g)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g) {γ : Fin g → Set F}
    (hγ : s.IsMeridianSystem γ)
    (h : ∀ i, range (L i) = (fun x => s.bicollar (x, 0)) '' γ i) :
    (∃! f, IsMeridianLink s ⟨L, f⟩) ∧ IsMeridianLink s ⟨L, 0⟩ :=
  have h0 : IsMeridianLink s ⟨L, 0⟩ := isMeridianLink_iff.2 ⟨rfl, γ, hγ, h⟩
  ⟨⟨0, h0, fun _ hf => (isMeridianLink_iff.1 hf).1⟩, h0⟩

/-- **Every system of meridians is a framed link.** -/
theorem exists_isMeridianLink_range (s : HeegaardSplitting oF g) {γ : Fin g → Set F}
    (hγ : s.IsMeridianSystem γ) : ∃ L, IsMeridianLink s L ∧
      ∀ i x, s.bicollar (x, 0) ∈ range (L.toLink i) ↔ x ∈ γ i := by
  obtain ⟨L, hL, -, h⟩ := exists_isMeridianLink s hγ
  refine ⟨L, hL, fun i x => ?_⟩
  have hinj : Function.Injective fun x => s.bicollar (x, 0) := fun y z h =>
    congrArg Prod.fst (s.injective h)
  rw [h i]
  exact hinj.mem_set_image

/-- The directions of the components do not matter. -/
theorem isMeridianLink_reorient {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (h : IsMeridianLink s L) (ε : Fin g → Bool) :
    IsMeridianLink s ⟨L.toLink.reorient ε, L.framing⟩ := by
  obtain ⟨h0, γ, hγ, h⟩ := isMeridianLink_iff.1 h
  refine isMeridianLink_iff.2 ⟨h0, γ, hγ, fun i => ?_⟩
  rw [← h i]
  exact (Function.Involutive.surjective (Knot.Link.flip_flip (ε i))).range_comp (L.toLink i)

/-- The numbering of the components does not matter. -/
theorem isMeridianLink_reindex {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (h : IsMeridianLink s L) (σ : Equiv.Perm (Fin g)) :
    IsMeridianLink s ⟨L.toLink.reindex σ, L.framing ∘ σ⟩ := by
  obtain ⟨h0, γ, ⟨h1, h2, h3, h4⟩, h⟩ := isMeridianLink_iff.1 h
  refine isMeridianLink_iff.2 ⟨by simp [h0], γ ∘ σ, ⟨fun i => h1 _, fun i j hij =>
    h2 (σ.injective.ne hij), ?_, fun i => h4 _⟩, fun i => h (σ i)⟩
  rwa [show ⋃ i, (γ ∘ σ) i = ⋃ i, γ i from σ.surjective.iUnion_comp γ]

/-- The components of a meridian link lie on the Heegaard surface. -/
theorem notMem_of_isMeridianLink {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (h : IsMeridianLink s L) (i : Fin g) (t : ℝ) :
    L.toLink i t ∉ s.lower ∧ L.toLink i t ∉ s.upper := by
  obtain ⟨-, γ, -, h⟩ := isMeridianLink_iff.1 h
  obtain ⟨x, -, hx⟩ := (h i).subset (mem_range_self t)
  have h' : s.bicollar (x, 0) ∈ ((s.lower : Set _) ∪ s.upper)ᶜ :=
    s.image_zero ▸ ⟨(x, 0), by simp, rfl⟩
  rw [← hx]
  simpa using h'

/-- In genus zero there are no meridians, and the empty link is the only meridian link. -/
theorem isMeridianLink_sphere (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsMeridianLink s L :=
  isMeridianLink_iff.2 ⟨Subsingleton.elim _ _, fun _ => ∅,
    SkeinHermitianFormSanity.isMeridianSystem_sphere s _, fun i => i.elim0⟩

/-- **The Clifford torus.**  A framed curve of slope `(p, q)` on the Clifford torus is a meridian
link of the first solid torus exactly if it is the meridian, `p = 0`, with the framing zero. -/
theorem isMeridianLink_torusCurve_iff {s : HeegaardSplitting _root_.Surface.torusOrientation 1}
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) {p q : ℤ}
    (hpq : IsCoprime p q)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : range (L.toLink 0) = (fun x => s.bicollar (x, 0)) '' Skein.torusCurve p q) :
    IsMeridianLink s L ↔ L.framing = 0 ∧ p = 0 := by
  rw [isMeridianLink_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨γ, ⟨-, -, -, hγ⟩, h⟩
    obtain ⟨D, hD, hDu, hDi, hDr⟩ := hγ 0
    let f : C(Circle, Circle × Circle) := ⟨fun z => (z ^ p, z ^ q), by fun_prop⟩
    have h1 := Clifford.degree_fst_eq_zero (f := f) hD (hu ▸ hDu) hDi (by
      rw [hDr, ← h 0, hL, hb, Skein.torusCurve, ← range_comp]
      rfl)
    rw [← h1]
    exact (Circle.degree_zpow p).symm
  · rintro rfl
    refine ⟨fun _ => Skein.torusCurve 0 1,
      SkeinHermitianFormSanity.isMeridianSystem_torusCurve hu hb, fun i => ?_⟩
    rw [Subsingleton.elim i 0, hL]
    rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hpq) with rfl | rfl
    · rfl
    · rw [← Skein.torusCurve_neg_neg 0 1, neg_zero]

/-- There is a splitting along the Clifford torus with a meridian link and a longitude of framing
zero, which is none. -/
theorem exists_isMeridianLink_and_not :
    ∃ (s : HeegaardSplitting _root_.Surface.torusOrientation 1)
      (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsMeridianLink s L ∧ L'.framing = 0 ∧
        range (L'.toLink 0) = (fun x => s.bicollar (x, 0)) '' Skein.torusCurve 1 0 ∧
        ¬ IsMeridianLink s L' := by
  obtain ⟨s, -, hu, hb⟩ := Clifford.exists_heegaardSplitting
  obtain ⟨L, hL, -⟩ := exists_isMeridianLink s
    (SkeinHermitianFormSanity.isMeridianSystem_torusCurve hu hb)
  obtain ⟨K, hK⟩ := Skein.exists_link_of_isSmoothLoop
    (Skein.isSmoothLoop_torusCurve (p := 1) (q := 0) isCoprime_one_left)
  obtain ⟨L', -, hL', -⟩ := exists_tube_of_link s K
  have h : range (L' 0) = (fun x => s.bicollar (x, 0)) '' Skein.torusCurve 1 0 := by
    rw [← hK, show K.carrier = range (K 0) from ciSup_unique (s := fun i => range (K i)),
      ← range_comp]
    exact congrArg range (funext (hL' 0))
  exact ⟨s, L, ⟨L', 0⟩, hL, rfl, h, fun h' =>
    one_ne_zero ((isMeridianLink_torusCurve_iff hu hb isCoprime_one_left h).1 h').2⟩

/-- **Meridians do not separate the surface.**  A small circle on a Heegaard torus bounds a disc of
the torus, and so a disc in the solid torus, but it is no meridian link with any framing. -/
theorem exists_forall_not_isMeridianLink
    (s : HeegaardSplitting _root_.Surface.torusOrientation 1) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      range (L 0) = range (fun t : ℝ =>
        s.bicollar ((Circle.exp (Real.cos t), Circle.exp (Real.sin t)), 0)) ∧
      ∀ f, ¬ IsMeridianLink s ⟨L, f⟩ := by
  set C := range fun t : ℝ => (Circle.exp (Real.cos t), Circle.exp (Real.sin t)) with hC
  obtain ⟨K, hK⟩ := Skein.exists_link_of_isSmoothLoop isSmoothLoop_smallCircle
  obtain ⟨L, -, hL, -⟩ := exists_tube_of_link s K
  have h : range (L 0) = (fun x => s.bicollar (x, 0)) '' C := by
    rw [hC, ← hK, show K.carrier = range (K 0) from ciSup_unique (s := fun i => range (K i)),
      ← range_comp]
    exact congrArg range (funext (hL 0))
  refine ⟨L, h.trans (range_comp _ _).symm, fun f hf => ?_⟩
  obtain ⟨-, γ, ⟨-, -, hc, -⟩, hγ⟩ := isMeridianLink_iff.1 hf
  have hinj : Function.Injective fun x => s.bicollar (x, 0) := fun x y e =>
    congrArg Prod.fst (s.injective e)
  have h1 : ⋃ i, γ i = C := (ciSup_unique (s := γ)).trans
    (hinj.image_injective ((hγ 0).symm.trans h))
  rw [h1] at hc
  -- the square of the distance in the angles
  let φ : Circle × Circle → ℝ := fun x =>
    Real.arccos (x.1 : ℂ).re ^ 2 + Real.arccos (x.2 : ℂ).re ^ 2
  have hφ : Continuous φ := by fun_prop
  have hφe : ∀ a b : ℝ, |a| ≤ Real.pi → |b| ≤ Real.pi →
      φ (Circle.exp a, Circle.exp b) = a ^ 2 + b ^ 2 := fun a b ha hb => by
    have hac : ∀ a : ℝ, |a| ≤ Real.pi → Real.arccos (Circle.exp a : ℂ).re = |a| := fun a ha => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
        Real.arccos_cos (abs_nonneg a) ha]
    simp only [φ, hac a ha, hac b hb, sq_abs]
  have hφC : ∀ x, φ x = 1 ↔ x ∈ C := by
    refine fun x => ⟨fun hx => ?_, ?_⟩
    · have hx' := hφe _ _ (Complex.abs_arg_le_pi x.1) (Complex.abs_arg_le_pi x.2)
      rw [Circle.exp_arg, Circle.exp_arg, hx] at hx'
      obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨⟨Complex.arg x.1, Complex.arg x.2⟩,
        mem_sphere_zero_iff_norm.2 (by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
          linarith)⟩
      have ht' := congrArg (Subtype.val : Circle → ℂ) ht
      rw [Circle.coe_exp] at ht'
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change Circle.exp (Real.cos t) = x.1
        rw [← Complex.exp_ofReal_mul_I_re, ht', Circle.exp_arg]
      · change Circle.exp (Real.sin t) = x.2
        rw [← Complex.exp_ofReal_mul_I_im, ht', Circle.exp_arg]
    · rintro ⟨t, rfl⟩
      rw [hφe _ _ ((Real.abs_cos_le_one t).trans (by linarith [Real.pi_gt_three]))
        ((Real.abs_sin_le_one t).trans (by linarith [Real.pi_gt_three]))]
      exact Real.cos_sq_add_sin_sq t
  have h0 : φ (Circle.exp 0, Circle.exp 0) = 0 := by
    rw [hφe 0 0 (by simp [Real.pi_pos.le]) (by simp [Real.pi_pos.le])]
    simp
  have h2 : φ (Circle.exp Real.pi, Circle.exp 0) = Real.pi ^ 2 := by
    rw [hφe Real.pi 0 (abs_of_pos Real.pi_pos).le (by simp [Real.pi_pos.le])]
    simp
  have h3 : 1 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨x, hx, hx1⟩ := hc.isPreconnected.intermediate_value
    (fun hx => zero_ne_one (h0.symm.trans ((hφC _).2 hx)))
    (fun hx => h3.ne ((hφC _).2 hx ▸ h2)) hφ.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨h0.trans_le zero_le_one, h2 ▸ h3.le⟩)
  exact hx ((hφC x).1 hx1)

end

end ComparisonTheorems.SkeinHermitianForm.MeridianLinkSanity
