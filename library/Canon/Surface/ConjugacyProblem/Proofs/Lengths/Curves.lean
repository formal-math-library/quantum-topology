/-
The circles of a necklace lifted to the cyclic coverings, as a short minimal family of curves.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Lines
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Cover
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lengths
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Homotopy.Lifting

/-!
# The curves over a necklace

Over each circle of a necklace of the base, a cyclic covering of degree `m` has at most `m`
closed curves, each covering the circle at most `m` times.  Together they are a family in minimal
position, as a line over a circle meets a line over another one at most once, and their classes
are short.  A parallel of each of them meets the graph of the necklace at most `2 m` times.

## Main definitions

* `NormalSurfaces.Conjugacy.AdaptedCover.liftBand`: a band over a lift of a band.

## Main results

* `NormalSurfaces.Conjugacy.exists_bandLifts`: the bands in the universal covering.
* `NormalSurfaces.Conjugacy.isTransverse_core`: two circles of a necklace are transverse.
* `NormalSurfaces.Conjugacy.exists_coverCurves`: the family.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Real
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  {n : ℕ} (N : Necklace X n)

/-- The transversality of two circles of a necklace. -/
theorem isTransverse_core {i j : ZMod n} (hij : i ≠ j) :
    ((N.isAnnularBand i).parallel 0).IsTransverse ((N.isAnnularBand j).parallel 0) := by
  have hb := N.isAnnularBand i
  refine (hb.isTransverse_parallel_iff _ 0).2 fun t ht h0 hderiv => ?_
  obtain ⟨⟨σ, y⟩, hσ⟩ := ht
  have hl := hb.isLocalDiffeomorph (σ, y)
  set g : ℝ → X := fun s => N.band j (s, 0)
  have hg : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g := ((N.isAnnularBand j).parallel 0).contMDiff_toFun
  have hgt : g t = N.band i (σ, y) := hσ.symm
  set γ : ℝ → ℝ × ℝ := fun s => hl.localInverse (g s)
  have hγt : γ t = (σ, y) := by
    show hl.localInverse (g t) = _
    rw [hgt]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hγ : ContDiffAt ℝ ∞ γ t := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t (g := hl.localInverse) ?_
      hg.contMDiffAt)
    rw [hgt]
    exact hl.localInverse_contMDiffAt
  have hev : ∀ᶠ s in 𝓝 t, g s = N.band i (γ s) := by
    filter_upwards [hg.continuous.continuousAt.eventually_mem
      (hl.localInverse.open_source.mem_nhds (by rw [hgt]; exact hl.localInverse_mem_source))]
      with s hs
    exact (hl.localInverse_right_inv hs).symm
  -- near the crossing the second circle stays in one fibre of the band
  have hfib : ∀ᶠ s in 𝓝 t, (γ s).1 = σ := by
    have hc : ContinuousAt (fun s => (γ s).1) t := hγ.continuousAt.fst
    have hnear : ∀ᶠ s in 𝓝 t, |(γ s).1 - σ| < 1 / 2 := by
      have h := (hc.sub continuousAt_const).abs (f := fun s => (γ s).1 - σ)
      exact h.eventually (gt_mem_nhds (by show |(γ t).1 - σ| < 1 / 2; rw [hγt]; norm_num))
    have hhalf : ∀ s, g s = N.band i (γ s) → ∃ c : ℤ, 2 * (γ s).1 = c := fun s hs => by
      have hmem : N.band i ((γ s).1, (γ s).2) ∈ N.core j := ⟨s, hs⟩
      rcases N.mem_band_iff.1 hmem with ⟨-, e⟩ | ⟨⟨m, hm⟩, -⟩ | ⟨⟨m, hm⟩, -⟩
      · exact absurd e hij.symm
      · exact ⟨2 * m, by push_cast; linarith⟩
      · exact ⟨1 + 2 * m, by push_cast; linarith⟩
    obtain ⟨c₀, hc₀⟩ := hhalf t (hev.self_of_nhds)
    rw [hγt] at hc₀
    filter_upwards [hev, hnear] with s hs hs'
    obtain ⟨c, hc⟩ := hhalf s hs
    have hlt : |((c - c₀ : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt] at hs' ⊢
      constructor <;> linarith
    have : c = c₀ := by
      have := Int.abs_lt_one_iff.1 (show |c - c₀| < 1 by exact_mod_cast hlt)
      omega
    subst this
    linarith
  -- so its height moves, as it is immersed
  have hsnd : deriv (fun s => (γ s).2) t = 0 := by
    rw [← hderiv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with s hs
    show (γ s).2 = bandHeight (N.band i) (g s)
    rw [hs, hb.bandHeight_apply]
  have hd : HasDerivAt γ 0 t := by
    have h1 : HasDerivAt (fun s => (γ s).1) 0 t :=
      (hasDerivAt_const t σ).congr_of_eventuallyEq hfib
    have h2 : HasDerivAt (fun s => (γ s).2) 0 t :=
      hsnd ▸ ((hγ.differentiableAt (by simp)).snd).hasDerivAt
    exact h1.prodMk h2
  refine ((N.isAnnularBand j).parallel 0).immersion t ?_
  have hcomp := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := N.band i) (f := γ)
    (hb.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) g t (1 : ℝ) = 0
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := g) (f := N.band i ∘ γ) hev, hcomp, mfderiv_eq_fderiv,
    hd.hasFDerivAt.fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (N.band i) (γ t) ((1 : ℝ) • (0 : ℝ × ℝ)) = 0
  rw [smul_zero]
  exact ContinuousLinearMap.map_zero _

variable {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → X}

omit [T2Space X] in
/-- **Bands in the universal covering.**  Each band lifts, and a deck transformation moves its
lift by one period. -/
theorem exists_bandLifts (hp : IsCoveringMap p) (hps : Surjective p) :
    ∃ (L : ZMod n → C(ℝ × ℝ, E)) (g : ZMod n → Canon.deckTransformations p),
      (∀ i q, p (L i q) = N.band i q) ∧ ∀ i s t, L i (s + 1, t) = g i • L i (s, t) := by
  choose y hy using fun i => hps (N.band i 0)
  choose L hL using fun i => (hp.existsUnique_continuousMap_lifts
    ⟨N.band i, (N.isAnnularBand i).contMDiff.continuous⟩ 0 (y i) (hy i)).exists
  have hLp : ∀ i q, p (L i q) = N.band i q := fun i => congrFun (hL i).2
  choose g hg using fun i => exists_deckTransformation_apply_eq hp
    (show p (L i (0 + 1, 0)) = p (L i (0, 0)) by
      rw [hLp, hLp, (N.isAnnularBand i).periodic])
  refine ⟨L, g, hLp, fun i s t => ?_⟩
  have h := hp.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => L i (q.1 + 1, q.2))
    (g₂ := fun q => g i • L i q) ((L i).continuous.comp (by fun_prop))
    ((g i).1.continuous.comp (L i).continuous) (funext fun q => by
      show p (L i (q.1 + 1, q.2)) = p (g i • L i q)
      rw [show p (g i • L i q) = p (L i q) from (g i).2 _, hLp, hLp,
        (N.isAnnularBand i).periodic]) (0, 0) (hg i).symm
  exact congrFun h (s, t)

variable {m : ℕ} {ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p}
  {M : MarkedSurface (m + 1)} (A : AdaptedCover p ψ M)

omit [T2Space X] in
/-- The orbits which the covering of the surface identifies. -/
theorem AdaptedCover.cover_eq_iff (hp : IsCoveringMap p) (a b : SurfaceGroup 2) (u : E) :
    A.cover (ψ a • u) = A.cover (ψ b • u) ↔ a * b⁻¹ ∈ (toGenusTwo m).range := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_deckTransformation_apply_eq A.isCoveringMap h
    obtain ⟨x, rfl⟩ := A.deck.surjective d
    rw [A.deck_smul, ← mul_smul, ← map_mul] at hd
    refine ⟨x, ?_⟩
    rw [← ψ.injective (eq_of_smul_eq_smul hp hd), mul_inv_cancel_right]
  · rintro ⟨x, hx⟩
    rw [show a = toGenusTwo m x * b by rw [hx, inv_mul_cancel_right], map_mul, mul_smul,
      ← A.deck_smul]
    exact (A.deck x).2 _

/-- The least power of an element which a conjugation brings into the image of genus `m + 1`. -/
theorem exists_pow_mem_range (hm : 0 < m) (z g : SurfaceGroup 2) :
    ∃ r : ℕ, 0 < r ∧ r ≤ m ∧
      ∀ l : ℤ, z * g ^ l * z⁻¹ ∈ (toGenusTwo m).range ↔ (r : ℤ) ∣ l := by
  classical
  have hex : ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ z * g ^ r * z⁻¹ ∈ (toGenusTwo m).range := by
    choose u k hk hu using fun j : Fin (m + 1) =>
      exists_eq_toGenusTwo_mul_pow hm (z * g ^ (j : ℕ))
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j => (⟨k j, hk j⟩ : Fin m)) (by simp)
    wlog hlt : (a : ℕ) < b generalizing a b
    · exact this b a hab.symm he.symm
        (lt_of_le_of_ne (not_lt.1 hlt) fun e => hab (Fin.ext e.symm))
    refine ⟨b - a, by omega, by omega, u b * (u a)⁻¹, ?_⟩
    have hkk : k a = k b := congrArg Fin.val he
    rw [map_mul, map_inv, eq_mul_inv_of_mul_eq (hu a).symm, eq_mul_inv_of_mul_eq (hu b).symm,
      hkk, pow_sub g hlt.le]
    group
  obtain ⟨h0, hle, hmem⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h0, hle, fun l => ?_⟩
  set r := Nat.find hex
  have hpow : ∀ q : ℤ, z * g ^ ((r : ℤ) * q) * z⁻¹ = (z * g ^ r * z⁻¹) ^ q := fun q => by
    rw [zpow_mul, zpow_natCast, conj_zpow]
  constructor
  · intro hl
    by_contra hdvd
    have hlt := Int.emod_lt_of_pos l (show (0 : ℤ) < r by exact_mod_cast h0)
    have hnn := Int.emod_nonneg l (show (r : ℤ) ≠ 0 by omega)
    have hne : l % r ≠ 0 := fun e => hdvd (Int.dvd_of_emod_eq_zero e)
    obtain ⟨r', hr'⟩ := Int.eq_ofNat_of_zero_le hnn
    refine Nat.find_min hex (m := r') (by omega) ⟨by omega, by omega, ?_⟩
    have hsplit : z * g ^ r' * z⁻¹ =
        (z * g ^ l * z⁻¹) * ((z * g ^ r * z⁻¹) ^ (l / r))⁻¹ := by
      rw [← hpow, ← zpow_natCast g r', ← hr', Int.emod_def, zpow_sub]
      group
    rw [hsplit]
    exact mul_mem hl (inv_mem (zpow_mem hmem _))
  · rintro ⟨q, rfl⟩
    rw [hpow]
    exact zpow_mem hmem _

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Two curves over different circles of the necklace are transverse where they meet. -/
theorem isTransverse_of_proj {i j : ZMod n} (hij : i ≠ j) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r')
    {a b : SimpleClosedCurve (𝓡 2) M.carrier}
    (ha : ∀ u, A.proj (a u) = N.band i ((r : ℝ) * u, 0))
    (hb : ∀ u, A.proj (b u) = N.band j ((r' : ℝ) * u, 0)) {s t : ℝ} (hst : a s = b t) :
    Submodule.span ℝ {a.velocity s, b.velocity t} = ⊤ := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) A.proj (a s)
  have hD : Bijective D :=
    (A.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (a s)).bijective
  have hvel : ∀ (f : SimpleClosedCurve (𝓡 2) M.carrier) (l : ZMod n) (k : ℕ),
      (∀ u, A.proj (f u) = N.band l ((k : ℝ) * u, 0)) → ∀ w : ℝ, f w = a s →
      D (f.velocity w) =
        (k : ℝ) • ((N.isAnnularBand l).parallel 0).velocity ((k : ℝ) * w) := by
    intro f l k hf w hw
    have h1 := mfderiv_comp (I' := 𝓡 2) w (g := A.proj) (f := f.toFun)
      (A.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff_toFun.mdifferentiableAt (by simp))
    have hlin : HasDerivAt (fun u : ℝ => (k : ℝ) * u) (k : ℝ) w := by
      simpa using (hasDerivAt_id w).const_mul (k : ℝ)
    have h2 := mfderiv_comp (I' := 𝓘(ℝ)) w
      (g := ((N.isAnnularBand l).parallel 0).toFun) (f := fun u : ℝ => (k : ℝ) * u)
      (((N.isAnnularBand l).parallel 0).contMDiff_toFun.mdifferentiableAt (by simp))
      hlin.differentiableAt.mdifferentiableAt
    rw [show A.proj ∘ f.toFun = ((N.isAnnularBand l).parallel 0).toFun ∘
      (fun u : ℝ => (k : ℝ) * u) from funext hf, h2,
      mfderiv_eq_fderiv, hlin.hasFDerivAt.fderiv] at h1
    have h3 := congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T 1) h1
    refine Eq.trans ?_ (h3.symm.trans ?_)
    · show D _ = mfderiv (𝓡 2) (𝓡 2) A.proj (f w) _
      rw [hw]
      rfl
    · show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) _ _ ((1 : ℝ) • (k : ℝ)) = _
      rw [one_smul]
      refine (congrArg _ (by simp : (k : ℝ) = (k : ℝ) • (1 : ℝ))).trans ?_
      exact map_smul _ _ _
  have hT := isTransverse_core N hij ((r : ℝ) * s) ((r' : ℝ) * t)
    (by
      show N.band i (_, 0) = N.band j (_, 0)
      rw [← ha, ← hb]
      exact congrArg A.proj hst)
  refine Submodule.map_injective_of_injective
    (f := (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) hD.1 ?_
  rw [Submodule.map_top, LinearMap.range_eq_top.2 hD.2, ← Submodule.span_image, image_pair]
  show Submodule.span ℝ {D _, D _} = ⊤
  rw [hvel a i r ha _ rfl, hvel b j r' hb _ hst.symm, ← hT, Submodule.span_insert,
    Submodule.span_insert
    (((N.isAnnularBand i).parallel 0).velocity _),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (by exact_mod_cast hr.ne')),
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (by exact_mod_cast hr'.ne'))]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A parallel of a curve over a circle meets the preimage of the graph twice for each turn. -/
theorem encard_parallel_inter_le {i : ZMod n} {r : ℕ} (hr0 : 0 < r) (hrm : r ≤ m)
    {e : ℝ × ℝ → M.carrier} (hb : IsAnnularBand (𝓡 2) e)
    (heproj : ∀ q, A.proj (e q) = N.band i ((r : ℝ) * q.1, q.2)) :
    ((hb.parallel 1).range ∩ A.proj ⁻¹' N.graph).encard ≤ ((2 * m : ℕ) : ℕ∞) := by
  refine (encard_le_encard (t := (fun c : ℕ => (hb.parallel 1) ((c : ℝ) / (2 * r))) ''
    (Finset.range (2 * r) : Set ℕ)) ?_).trans ((encard_image_le _ _).trans ?_)
  · rintro _ ⟨⟨t, rfl⟩, hmem⟩
    obtain ⟨j, hi⟩ := mem_iUnion.1 hmem
    have hi' : N.band i ((r : ℝ) * t, 1) ∈ N.core j := heproj (t, 1) ▸ hi
    obtain ⟨c, hc⟩ : ∃ c : ℤ, 2 * ((r : ℝ) * t) = c := by
      rcases N.mem_band_iff.1 hi' with ⟨h0, -⟩ | ⟨⟨q, hq⟩, -⟩ | ⟨⟨q, hq⟩, -⟩
      · exact absurd h0 one_ne_zero
      · exact ⟨2 * q, by push_cast; linarith⟩
      · exact ⟨1 + 2 * q, by push_cast; linarith⟩
    have h2r : (0 : ℤ) < 2 * r := by omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg c h2r.ne')
    refine ⟨a, by
      have := Int.emod_lt_of_pos c h2r
      simp only [Finset.coe_range, mem_Iio]; omega, ?_⟩
    have ht : t = (a : ℝ) / (2 * r) + ((c / (2 * r) : ℤ) : ℝ) := by
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
      have hsum : ((a : ℤ) : ℝ) + 2 * (r : ℝ) * ((c / (2 * r) : ℤ) : ℝ) = c := by
        exact_mod_cast ha ▸ Int.emod_add_mul_ediv c (2 * r)
      push_cast at hsum
      field_simp
      linarith
    show e (_, 1) = e (t, 1)
    rw [ht, hb.apply_add_int]
  · rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
    exact_mod_cast Nat.mul_le_mul_left 2 hrm

/-- The band over a lift of a band, moved by an element and run through `r` times. -/
def AdaptedCover.liftBand (L : C(ℝ × ℝ, E)) (z : SurfaceGroup 2) (r : ℕ) (q : ℝ × ℝ) :
    M.carrier :=
  A.cover (ψ z • L ((r : ℝ) * q.1, q.2))

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The band over a lift lies over its band. -/
theorem proj_liftBand {i : ZMod n} {L : C(ℝ × ℝ, E)} (hLp : ∀ q, p (L q) = N.band i q)
    (z : SurfaceGroup 2) (r : ℕ) (q : ℝ × ℝ) :
    A.proj (A.liftBand L z r q) = N.band i ((r : ℝ) * q.1, q.2) := by
  show A.proj (A.cover _) = _
  rw [A.proj_cover, show p (ψ z • L _) = p (L _) from (ψ z).2 _, hLp]

omit [T2Space X] in
/-- The covering identifies lifts which differ by periods and by the image. -/
theorem cover_shift_iff (hp : IsCoveringMap p) {L : C(ℝ × ℝ, E)}
    {g : Canon.deckTransformations p} (hLg : ∀ s t, L (s + 1, t) = g • L (s, t))
    (a b : SurfaceGroup 2) (l : ℤ) (s t : ℝ) :
    A.cover (ψ a • L (s + l, t)) = A.cover (ψ b • L (s, t)) ↔
      a * ψ.symm g ^ l * b⁻¹ ∈ (toGenusTwo m).range := by
  have hint : L (s + l, t) = g ^ l • L (s, t) :=
    deckTransformations_apply_add_int (f := fun s => L (s, t)) g (fun s => hLg s t) s l
  rw [hint, ← mul_smul, show g ^ l = ψ (ψ.symm g ^ l) by rw [map_zpow, ψ.apply_symm_apply],
    ← map_mul]
  exact A.cover_eq_iff hp _ _ _

omit [T2Space X] in
/-- The band over a lift closes up after the least power which comes into the image. -/
theorem isAnnularBand_liftBand (hp : IsCoveringMap p) {i : ZMod n} {L : C(ℝ × ℝ, E)}
    {g : Canon.deckTransformations p} (hLp : ∀ q, p (L q) = N.band i q)
    (hLg : ∀ s t, L (s + 1, t) = g • L (s, t)) {z : SurfaceGroup 2} {r : ℕ} (hr0 : 0 < r)
    (hr : ∀ l : ℤ, z * ψ.symm g ^ l * z⁻¹ ∈ (toGenusTwo m).range ↔ (r : ℤ) ∣ l) :
    IsAnnularBand (𝓡 2) (A.liftBand L z r) := by
  set e := A.liftBand L z r
  have heproj : ∀ q, A.proj (e q) = N.band i ((r : ℝ) * q.1, q.2) := proj_liftBand N A hLp z r
  have hec : Continuous e := A.isCoveringMap.continuous.comp
    ((ψ z).1.continuous.comp (L.continuous.comp (by fun_prop)))
  have hel : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := fun q => by
    let S : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (r : ℝ) (by exact_mod_cast hr0.ne'))).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)
    refine IsLocalDiffeomorphAt.of_comp (A.isLocalDiffeomorph _) hec.continuousAt ?_
    rw [show A.proj ∘ e = N.band i ∘ S.toDiffeomorph from funext fun q => heproj q]
    exact IsLocalDiffeomorphAt.comp (K := 𝓡 2) (P := X) (S.toDiffeomorph.isLocalDiffeomorph q)
      ((N.isAnnularBand i).isLocalDiffeomorph _)
  refine ⟨hel.contMDiff, fun s t => ?_, fun u v huv => ?_,
    fun q => (hel.mfderivToContinuousLinearEquiv (by simp) q).bijective⟩
  · show A.cover (ψ z • L ((r : ℝ) * (s + 1), t)) = _
    rw [show (r : ℝ) * (s + 1) = (r : ℝ) * s + ((r : ℤ) : ℝ) by push_cast; ring]
    exact (cover_shift_iff A hp hLg _ _ _ _ _).2 ((hr _).2 dvd_rfl)
  · obtain ⟨ht, l, hl⟩ := (N.isAnnularBand i).injective_mod
      ((r : ℝ) * u.1, u.2) ((r : ℝ) * v.1, v.2) (by rw [← heproj, ← heproj, huv])
    simp only at ht hl
    refine ⟨ht, ?_⟩
    have hcov : A.cover (ψ z • L ((r : ℝ) * u.1 + l, u.2)) =
        A.cover (ψ z • L ((r : ℝ) * u.1, u.2)) := by
      rw [← hl, ht]
      exact (huv.trans rfl).symm.trans (by rw [← ht]; rfl)
    obtain ⟨q, hq⟩ := (hr l).1 ((cover_shift_iff A hp hLg _ _ _ _ _).1 hcov)
    refine ⟨q, mul_left_cancel₀ (show (r : ℝ) ≠ 0 by exact_mod_cast hr0.ne') ?_⟩
    rw [mul_add, hl, hq]
    push_cast
    ring

omit [T2Space X] in
/-- Two curves over one circle which meet are the same. -/
theorem range_liftBand_eq (hp : IsCoveringMap p) {i : ZMod n} {L : C(ℝ × ℝ, E)}
    {g : Canon.deckTransformations p} (hLp : ∀ q, p (L q) = N.band i q)
    (hLg : ∀ s t, L (s + 1, t) = g • L (s, t)) {a b : SurfaceGroup 2} {ra rb : ℕ} (ha : 0 < ra)
    (hb : 0 < rb) {s t : ℝ} (hst : A.liftBand L a ra (s, 0) = A.liftBand L b rb (t, 0)) :
    (range fun u => A.liftBand L a ra (u, 0)) = range fun u => A.liftBand L b rb (u, 0) := by
  obtain ⟨-, l, hl⟩ := (N.isAnnularBand i).injective_mod ((rb : ℝ) * t, 0) ((ra : ℝ) * s, 0)
    (by
      rw [← proj_liftBand N A hLp b rb (t, 0), ← proj_liftBand N A hLp a ra (s, 0)]
      exact congrArg A.proj hst.symm)
  simp only at hl
  have hmem : a * ψ.symm g ^ l * b⁻¹ ∈ (toGenusTwo m).range :=
    (cover_shift_iff A hp hLg a b l _ 0).1 (by rw [← hl]; exact hst)
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨((ra : ℝ) * u - l) / rb, ?_⟩
    show A.cover _ = A.cover _
    rw [mul_div_cancel₀ _ (by exact_mod_cast hb.ne' : (rb : ℝ) ≠ 0)]
    rw [← (cover_shift_iff A hp hLg a b l _ 0).2 hmem, sub_add_cancel]
  · rintro _ ⟨u, rfl⟩
    refine ⟨((rb : ℝ) * u + l) / ra, ?_⟩
    show A.cover _ = A.cover _
    rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne' : (ra : ℝ) ≠ 0)]
    exact (cover_shift_iff A hp hLg a b l _ 0).2 hmem

/-- Curves over two circles are in minimal position, as two lines over them meet once. -/
theorem isMinimalWith_of_proj (hp : IsCoveringMap p) (o : ManifoldOrientation (𝓡 2) M.carrier)
    {i j : ZMod n} {ra rb : ℕ} (ha0 : 0 < ra) (hb0 : 0 < rb)
    {a b : SimpleClosedCurve (𝓡 2) M.carrier} (htr : a.IsTransverse b)
    (hne : ∀ s t, a s = b t → i ≠ j) (ha : ∀ u, A.proj (a u) = N.band i ((ra : ℝ) * u, 0))
    (hb : ∀ u, A.proj (b u) = N.band j ((rb : ℝ) * u, 0)) : a.IsMinimalWith b := by
  refine ((SimpleClosedCurve.isMinimalWith_or_exists_return o htr A.isCoveringMap
    A.surjective).resolve_right ?_).1
  rintro ⟨β, α, φ₀, φ₁, u, v, hβ, hα, hlt, -, -, hu, hv⟩
  have hij : i ≠ j := hne u φ₀ (by rw [← hα, ← hβ, hu])
  have hline : ∀ (l : ZMod n) (r : ℕ), 0 < r → ∀ (c : SimpleClosedCurve (𝓡 2) M.carrier),
      (∀ u, A.proj (c u) = N.band l ((r : ℝ) * u, 0)) → ∀ (f : C(ℝ, E)),
      (∀ t, A.cover (f t) = c t) → ∀ s, p (f (s / r)) = N.band l (s, 0) :=
    fun l r hr c hc f hf s => by
      rw [← A.proj_cover, hf, hc, mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  have hrc : ∀ (r : ℕ) (w : ℝ), 0 < r → (r : ℝ) * w / r = w := fun r w hr =>
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')
  have hlα := hline i ra ha0 a ha α hα
  obtain ⟨D, hD, hDu⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := α u) (i := i)
    (show p (α u) ∈ N.core i from
      ⟨ra * u, by show N.band i (_, 0) = _; rw [← hlα, hrc _ _ ha0]⟩)
  have hαD : ∀ w, α w ∈ D.1.2 := fun w => hrc ra w ha0 ▸ Necklace.line_mem_of_mem
    hlα (α.continuous.comp (by fun_prop)) hD (u := ra * u) ((hrc ra u ha0).symm ▸ hDu) _
  have := Necklace.eq_of_line_mem (hp := hp) (hline j rb hb0 b hb β hβ)
    (β.continuous.comp (by fun_prop)) (hD ▸ hij) (u := rb * φ₀) (u' := rb * φ₁)
    (by rw [hrc _ _ hb0, ← hu]; exact hαD u) (by rw [hrc _ _ hb0, ← hv]; exact hαD v)
  exact absurd (mul_left_cancel₀ (by exact_mod_cast hb0.ne') this) hlt.ne

omit [T2Space X] in
/-- No three circles of a necklace meet in a point. -/
theorem not_mem_three_cores {i j k : ZMod n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {y : X}
    (hi : y ∈ N.core i) (hj : y ∈ N.core j) : y ∉ N.core k := fun hk => by
  have hpl : ∀ {i j : ZMod n}, i ≠ j → y ∈ N.core i → y ∈ N.core j → N.plane i ≠ N.plane j :=
    fun hne hi hj e => disjoint_left.1 (N.disjoint_of_plane_eq _ _ hne e) hi hj
  have e1 := hpl hij hi hj
  have e2 := hpl hki hk hi
  have e3 := hpl hkj hk hj
  revert e1 e2 e3
  cases N.plane i <;> cases N.plane j <;> cases N.plane k <;> simp

/-- The class of a curve over a circle is short. -/
theorem exists_short_class (hm : 0 < m) (hp : IsCoveringMap p) {i : ZMod n} {L : C(ℝ × ℝ, E)}
    {g : Canon.deckTransformations p} (hLp : ∀ q, p (L q) = N.band i q)
    (hLg : ∀ s t, L (s + 1, t) = g • L (s, t)) {K₀ : ℕ} (hK₀ : HasLengthLE (ψ.symm g) K₀)
    {z : SurfaceGroup 2} {r : ℕ} (hr0 : 0 < r) (hrm : r ≤ m)
    (hr : ∀ l : ℤ, z * ψ.symm g ^ l * z⁻¹ ∈ (toGenusTwo m).range ↔ (r : ℤ) ∣ l) :
    ∃ x, x ≠ 1 ∧ LoopRepresents (fun t => A.liftBand L z r (t, 0)) (M.elt x) ∧
      classLength (elementClass x) ≤ (4 * m + 1) * (m * K₀ + 2 * m) := by
  obtain ⟨x, hx⟩ := (hr _).2 (dvd_refl (r : ℤ))
  rw [zpow_natCast] at hx
  have hper : ∀ t : ℝ, ψ z • L ((r : ℝ) * (t + 1), 0) =
      A.deck x • ψ z • L ((r : ℝ) * t, 0) := fun t => by
    rw [A.deck_smul, hx, ← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul, mul_smul,
      map_pow, ψ.apply_symm_apply,
      show (r : ℝ) * (t + 1) = (r : ℝ) * t + ((r : ℤ) : ℝ) by push_cast; ring]
    exact congrArg (ψ z • ·) ((deckTransformations_apply_add_int (f := fun s => L (s, 0)) g
      (fun s => hLg s 0) _ _).trans (by rw [zpow_natCast]))
  refine ⟨x, fun hx1 => ?_, A.loopRepresents
    ⟨fun t => ψ z • L ((r : ℝ) * t, 0),
      (ψ z).1.continuous.comp (L.continuous.comp (by fun_prop))⟩ x hper, ?_⟩
  · have h0 := hper 0
    rw [hx1, map_one, one_smul] at h0
    have hinj := Necklace.injective_line hp (j := i) (fun s => hLp (s, 0))
      (L.continuous.comp (by fun_prop)) (smul_left_cancel _ h0)
    have : (0 : ℝ) < r := by exact_mod_cast hr0
    linarith
  · refine classLength_le_iff_isSmallClass.2 (exists_conj_hasLengthLE hm (z := z⁻¹) ?_)
    rw [hx, show z⁻¹ * (z * ψ.symm g ^ r * z⁻¹) * z⁻¹⁻¹ = ψ.symm g ^ r by group, ← zpow_natCast]
    exact (hK₀.zpow _).mono (Nat.mul_le_mul_right _ (by simpa using hrm))

/-- **The curves over a necklace.**  They are in minimal position, fill the preimage of the graph,
are short, and have parallels which meet the graph little. -/
theorem exists_coverCurves [NeZero n] (hm : 0 < m) (hp : IsCoveringMap p)
    {L : ZMod n → C(ℝ × ℝ, E)} {g : ZMod n → Canon.deckTransformations p}
    (hLp : ∀ i q, p (L i q) = N.band i q) (hLg : ∀ i s t, L i (s + 1, t) = g i • L i (s, t))
    {K₀ : ℕ} (hK₀ : ∀ i, HasLengthLE (ψ.symm (g i)) K₀) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℝ × ℝ → M.carrier)
      (he : ∀ j, IsAnnularBand (𝓡 2) (e j)),
      Fintype.card ι ≤ n * m ∧
      SimpleClosedCurve.IsMinimalFamily (fun j => (he j).parallel 0) ∧
      (⋃ j, ((he j).parallel 0).range) = A.proj ⁻¹' N.graph ∧
      (∀ j, ∃ x, x ≠ 1 ∧ LoopRepresents ((he j).parallel 0).toFun (M.elt x) ∧
        classLength (elementClass x) ≤ (4 * m + 1) * (m * K₀ + 2 * m)) ∧
      ∀ j, (((he j).parallel 1).range ∩ A.proj ⁻¹' N.graph).encard ≤ ((2 * m : ℕ) : ℕ∞) := by
  classical
  set h : Fin m → SurfaceGroup 2 := fun k => turnGen ^ (k : ℕ)
  choose r hr0 hrm hr using fun ik : ZMod n × Fin m =>
    exists_pow_mem_range hm (h ik.2) (ψ.symm (g ik.1))
  let e : ZMod n × Fin m → ℝ × ℝ → M.carrier := fun ik => A.liftBand (L ik.1) (h ik.2) (r ik)
  have heproj : ∀ ik q, A.proj (e ik q) = N.band ik.1 ((r ik : ℝ) * q.1, q.2) := fun ik =>
    proj_liftBand N A (hLp ik.1) _ _
  have hb : ∀ ik, IsAnnularBand (𝓡 2) (e ik) := fun ik =>
    isAnnularBand_liftBand N A hp (hLp ik.1) (hLg ik.1) (hr0 ik) (hr ik)
  let d : ZMod n × Fin m → SimpleClosedCurve (𝓡 2) M.carrier := fun ik => (hb ik).parallel 0
  have hmeet : ∀ a b s t, d a s = d b t → a.1 = b.1 → (d a).range = (d b).range := by
    rintro ⟨i, a⟩ ⟨i', b⟩ s t hst (rfl : i = i')
    exact range_liftBand_eq N A hp (hLp i) (hLg i) (hr0 _) (hr0 _) hst
  obtain ⟨S, -, hS⟩ := exists_subset_bijOn (univ : Set (ZMod n × Fin m)) fun ik => (d ik).range
  have hne : ∀ {a b : S}, a ≠ b → ∀ {s t}, d a.1 s = d b.1 t → a.1.1 ≠ b.1.1 := fun hab _ _ hst e =>
    hab (Subtype.ext (hS.injOn (Subtype.coe_prop _) (Subtype.coe_prop _) (hmeet _ _ _ _ hst e)))
  obtain ⟨o⟩ := M.nonempty_orientation
  have htr : ∀ {a b : S}, a ≠ b → (d a.1).IsTransverse (d b.1) := fun hab s t hst =>
    isTransverse_of_proj N A (hne hab hst) (hr0 _) (hr0 _) (fun u => heproj _ (u, 0))
      (fun u => heproj _ (u, 0)) hst
  refine ⟨S, inferInstance, fun j => e j.1, fun j => hb j.1, ?_,
    ⟨fun a b hab => htr hab, fun a b hab => isMinimalWith_of_proj N A hp o (hr0 a.1) (hr0 b.1)
      (htr hab) (fun s t hst => hne hab hst) (fun u => heproj _ (u, 0)) (fun u => heproj _ (u, 0)),
      ?_⟩, ?_,
    fun j => exists_short_class N A hm hp (hLp _) (hLg _) (hK₀ _) (hr0 j.1) (hrm _) (hr j.1),
    fun j => encard_parallel_inter_le N A (hr0 _) (hrm _) (hb j.1) (heproj j.1)⟩
  · exact (Fintype.card_subtype_le _).trans (by simp)
  · -- no three in a point
    intro a b c hab hca hcb
    refine disjoint_left.2 fun z ⟨⟨s, hs⟩, t, ht⟩ ⟨w, hw⟩ => ?_
    have hcore : ∀ (j : ZMod n × Fin m) {u}, d j u = z → A.proj z ∈ N.core j.1 := fun j u hu =>
      ⟨r j * u, by rw [← hu]; exact (heproj j (u, 0)).symm⟩
    exact not_mem_three_cores N (hne hab (hs.trans ht.symm)) (hne hca (hw.trans hs.symm))
      (hne hcb (hw.trans ht.symm)) (hcore _ hs) (hcore _ ht) (hcore _ hw)
  · refine subset_antisymm (iUnion_subset fun j => ?_) fun z hz => ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨j.1.1, r j.1 * t, (heproj j.1 (t, 0)).symm⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs⟩ := hi
    obtain ⟨v, rfl⟩ := A.surjective z
    obtain ⟨w, hw⟩ := exists_deckTransformation_apply_eq hp
      (show p v = p (L i (s, 0)) by rw [← A.proj_cover, ← hs, hLp])
    obtain ⟨x, k, hk, hz'⟩ := exists_eq_toGenusTwo_mul_pow hm (ψ.symm w)
    obtain ⟨j, hjS, hjr⟩ := hS.surjOn ⟨(i, ⟨k, hk⟩), mem_univ _, rfl⟩
    refine mem_iUnion.2 ⟨⟨j, hjS⟩, ?_⟩
    show A.cover v ∈ (d j).range
    rw [show (d j).range = _ from hjr, ← hw, ← ψ.apply_symm_apply w]
    refine ⟨s / r (i, ⟨k, hk⟩), ?_⟩
    show A.cover _ = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast (hr0 _).ne' : (r (i, ⟨k, hk⟩) : ℝ) ≠ 0)]
    refine ((A.cover_eq_iff hp _ _ _).2 ?_).symm
    exact ⟨x, by rw [hz', mul_inv_cancel_right]⟩

end NormalSurfaces.Conjugacy

end
