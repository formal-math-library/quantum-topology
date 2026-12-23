import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InadmissibleVertex
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Negligible
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue

/-!
# A vertex with inadmissible numbers of strands

At a flat row of `a + b` strands, a link that realises a matching through `c` middle points, with
`a`, `b`, `c` of vanishing truncated Clebsch–Gordan coefficient, is taken by a linear map that
kills negligible elements into the span of the matchings that turn inside one of the two bundles
on the top line or send fewer strands through it.

## Main results

* `Canon.Skein.BoxAlgebra.mem_span_hasTopTurn`
* `Canon.Skein.BoxAlgebra.mem_span_hasTopTurn_of_orderOf`
-/

noncomputable section

open Set Function Bundle Module CategoryTheory Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open TL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {o : ManifoldOrientation J M} {p : M → F} {s : F → M}
  {K : Type*} [Field K] {A : Kˣ} {δ : K} {V : Type*} [AddCommGroup V] [Module K V]
  {q : SkeinModule o K A →ₗ[K] V} {W : FibreWindow I o p} {C : Set (TangentBundle J M)}

/-- **An inadmissible vertex reduces.** Where negligible elements are killed, a matching through
`c` middle points with vanishing truncated Clebsch–Gordan coefficient is a combination of
matchings with a turn on the top line. -/
theorem mem_span_hasTopTurn (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) {k : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
    (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) (hk : 1 ≤ k) {a b c i : ℕ} (ha : a ≤ k)
    (hb : b ≤ k) (hc : c ≤ k) (habc : truncatedCG k a b c = 0) (hN : c + 2 * i = a + b)
    {x : Fin (a + b) → ℝ}
    (hneg : ∀ z : TemperleyLieb δ (a + b), TL.IsNegligible z.asHom → z ∈ killed I p δ q x)
    (hC : IsFlatRow W C x) (F₀ : PlanarMatching (a + b) c) (T : PlanarMatching c (a + b)) {e : ℕ}
    {L : FramedLink J M} (hL : Realises W C x (F₀.comp T) e L) :
    q (SkeinModule.mk o K A L) ∈ Submodule.span K
      {y | ∃ (D' : PlanarMatching (a + b) (a + b)) (e' : ℕ) (L' : FramedLink J M),
        D'.HasTopTurn a b i ∧ Realises W C x D' e' L' ∧ y = q (SkeinModule.mk o K A L')} := by
  set S : Submodule K V := Submodule.span K
    {y | ∃ (D' : PlanarMatching (a + b) (a + b)) (e' : ℕ) (L' : FramedLink J M),
      D'.HasTopTurn a b i ∧ Realises W C x D' e' L' ∧ y = q (SkeinModule.mk o K A L')}
  obtain ⟨val, hval⟩ := hC.exists_isRowValue (A := A) hE hps hδA hδ
  let below : (TLCat.of δ c ⟶ TLCat.of δ (a + b)) →ₗ[K] TemperleyLieb δ (a + b) :=
    Linear.leftComp K _ (diagram δ F₀)
  have hnegbelow : ∀ z, TL.IsNegligible z → q (val (below z)) = 0 := fun z hz =>
    mem_killed.1 (hneg _ (hz.comp_left _)) W C val hC hval
  have hturn : ∀ f ∈ turnSpan δ a b c, q (val (below f)) ∈ S := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨X, hX, rfl⟩ := h
      obtain ⟨e', L', hL'⟩ := hC.exists_realises hps.isLineFibred (F₀.comp X)
      have hm := congrArg q (hval _ _ _ hL')
      rw [map_smul] at hm
      rw [show below (diagram δ X) = diagram δ F₀ ≫ diagram δ X from rfl, diagram_comp, map_smul,
        map_smul, ← inv_smul_smul₀ (pow_ne_zero e' hδ) (q (val _)), ← hm]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span
        ⟨_, e', L', PlanarMatching.hasTopTurn_comp F₀ hN hX, hL', rfl⟩))
    | zero => simp
    | add f g _ _ hf hg => rw [map_add, map_add, map_add]; exact S.add_mem hf hg
    | smul r f _ hf => rw [map_smul, map_smul, map_smul]; exact S.smul_mem r hf
  obtain ⟨z, hz, hzD⟩ := exists_isNegligible_sub_mem hu h0 hk ha hb hc habc T
  have h := hturn _ hzD
  rw [map_sub, map_sub, map_sub, hnegbelow z hz, zero_sub, S.neg_mem_iff,
    show below (diagram δ T) = diagram δ F₀ ≫ diagram δ T from rfl, diagram_comp, map_smul,
    map_smul] at h
  rw [hval _ _ _ hL, map_smul]
  exact S.smul_mem _ ((S.smul_mem_iff (pow_ne_zero _ hδ)).1 h)

/-- **An inadmissible vertex at a root of unity.** If `A ^ 4` has order `r ≥ 3` and the map kills
every threading of the colour `r - 1`, an inadmissible vertex with colours at most `r - 2`
reduces. -/
theorem mem_span_hasTopTurn_of_orderOf [J.Boundaryless] (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) {r : ℕ} (hr : 3 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink J M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    {a b c i : ℕ} (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2)
    (habc : truncatedCG (r - 2) a b c = 0) (hN : c + 2 * i = a + b) {x : Fin (a + b) → ℝ}
    (hC : IsFlatRow W C x) (F₀ : PlanarMatching (a + b) c) (T : PlanarMatching c (a + b)) {e : ℕ}
    {L : FramedLink J M} (hL : Realises W C x (F₀.comp T) e L) :
    q (SkeinModule.mk o K A L) ∈ Submodule.span K
      {y | ∃ (D' : PlanarMatching (a + b) (a + b)) (e' : ℕ) (L' : FramedLink J M),
        D'.HasTopTurn a b i ∧ Realises W C x D' e' L' ∧ y = q (SkeinModule.mk o K A L')} := by
  have hδ : δ ≠ 0 := by
    have h := eval_S_ne_zero hA hδA (j := 1) (by omega)
    rwa [Nat.cast_one, Chebyshev.S_one, eval_X] at h
  refine mem_span_hasTopTurn hE hps hδA hδ (k := r - 2)
    (fun j _ hj => eval_S_ne_zero hA hδA (by omega)) ?_ (by omega) ha hb hc habc hN
    (fun z hz => negligible_mem_killed hE hps hδA hδ (by omega) hA hrK hq hz x) hC F₀ T hL
  rw [show r - 2 + 1 = r - 1 by omega, hδA]
  have h := chebyshevS_eq_zero_of_isPrimitiveRoot_sq (by omega) (isPrimitiveRoot_sq_neg_sq hA)
  rwa [show ((-A ^ 2 : Kˣ) : K) + (((-A ^ 2)⁻¹ : Kˣ) : K) =
    -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 by simp [inv_pow, sub_eq_add_neg]] at h

end Canon.Skein.BoxAlgebra
