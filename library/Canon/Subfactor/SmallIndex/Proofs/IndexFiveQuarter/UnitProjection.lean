import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.BottomSymmetry
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.Subfactor.Normalizer.OnSpace
import Canon.Subfactor.Witnesses.StandardInvariantExistence

/-!
# Projections of the weight of a Jones projection

`HasUnitProjection G i` asks `A i (i + 2)` for a projection other than `e (i + 1)` with its
expectation onto the scalars: a vertex of weight one at depth two of the principal graph for
`i = 0`, of the dual one for `i = 1`. It is invariant under isomorphism and moves by one step under
duality. An intermediate factor of index two at the bottom gives it for `i = 0`; for
`i = 1` some automorphism of the larger factor other than the identity fixes the smaller one.

## Main definitions

* `FarTopology.Subfactor.HasUnitProjection G i`

## Main results

* `FarTopology.Subfactor.hasUnitProjection_congr`
* `FarTopology.Subfactor.hasUnitProjection_zero_of_intermediate`
* `FarTopology.Subfactor.exists_symmetry_of_hasUnitProjection`
-/

open Subfactor Subfactor.Tower SmallIndexSubfactors
open VonNeumannAlgebra (jonesIndex)

universe u v w x

namespace FarTopology.Subfactor

variable {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type x} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- `A i (i + 2)` has a projection other than `e (i + 1)` with the same expectation onto the
scalars. -/
def HasUnitProjection (G : CommutingSquareLattice 𝔄) (i : ℕ) : Prop :=
  ∃ p q : G.alg i (i + 1 + 1), IsStarProjection (p : 𝔄) ∧ (q : 𝔄) = G.e (i + 1) ∧ p ≠ q ∧
    G.condR i i (G.condR i (i + 1) p) = G.condR i i (G.condR i (i + 1) q)

variable {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}

/-- An isomorphism carries the projection. -/
theorem HasUnitProjection.of_isomorphic {i : ℕ} (h : HasUnitProjection G i)
    (e : G.Isomorphic G') : HasUnitProjection G' i := by
  obtain ⟨p, q, hp, hq, hne, hE⟩ := h
  obtain ⟨φ, hφ, he, hR, -⟩ := e
  let f : ∀ {j}, G.alg i j → G'.alg i j := fun {j} y => ⟨φ y, (hφ i j y).1 y.2⟩
  have hf : ∀ j (y : G.alg i (j + 1)), f (G.condR i j y) = G'.condR i j (f y) := fun j y =>
    Subtype.ext (hR i j y (f y) rfl)
  refine ⟨f p, f q, hp.map φ, (congrArg φ hq).trans (he _), fun h' => ?_, ?_⟩
  · exact hne (Subtype.ext (EquivLike.injective φ (congrArg Subtype.val h')))
  · rw [← hf, ← hf, ← hf, ← hf, hE]

/-- The property of the dual lattice is that of the lattice one step up. -/
theorem hasUnitProjection_iff_of_isDual {i : ℕ} (h : G.IsDual G') :
    HasUnitProjection G' i ↔ HasUnitProjection G (i + 1) := by
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, -⟩ := h
  let f : ∀ {j}, G'.alg i j → G.alg (i + 1) (j + 1) := fun {j} y => ⟨ψ y, (hmem i j y).1 y.2⟩
  have hinj : ∀ {j}, Function.Injective (f (j := j)) := fun {j} y z hyz =>
    Subtype.ext (hψ (congrArg Subtype.val hyz))
  have hf : ∀ j (y : G'.alg i (j + 1)),
      f (G'.condR i j y) = G.condR (i + 1) (j + 1) (f y) := fun j y =>
    Subtype.ext (hR i j y (f y) rfl)
  constructor
  · rintro ⟨p, q, hp, hq, hne, hE⟩
    refine ⟨f p, f q, hp.map ψ, (congrArg ψ hq).trans (he _ (by omega)), hinj.ne hne, ?_⟩
    rw [← hf, ← hf, ← hf, ← hf, hE]
  · rintro ⟨p, q, hp, hq, hne, hE⟩
    have lift : ∀ y : G.alg (i + 1) (i + 1 + 1 + 1), ∃ z : G'.alg i (i + 1 + 1), f z = y :=
      fun y => by
        obtain ⟨z, hz⟩ := hsurj i (i + 1 + 1) y y.2
        exact ⟨⟨z, (hmem i _ z).2 (hz ▸ y.2)⟩, Subtype.ext hz⟩
    obtain ⟨p, rfl⟩ := lift p
    obtain ⟨q, rfl⟩ := lift q
    refine ⟨p, q, ⟨hψ ?_, hψ ?_⟩, hψ (hq.trans (he _ (by omega)).symm), fun h' => hne (h' ▸ rfl),
      hinj ?_⟩
    · rw [map_mul]; exact hp.isIdempotentElem
    · rw [map_star]; exact hp.isSelfAdjoint
    · rw [hf, hf, hf, hf, hE]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- Any standard invariant shows the property when one does. -/
theorem hasUnitProjection_congr (h : HaveIsomorphicStandardInvariants N M P Q)
    (hG : IsStandardInvariant N M G) (hG' : IsStandardInvariant P Q G') (i : ℕ) :
    HasUnitProjection G i ↔ HasUnitProjection G' i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, e⟩ := h
  have e' := ((standardInvariant_isomorphic hG h₁).trans e).trans
    (standardInvariant_isomorphic h₂ hG')
  exact ⟨fun h => h.of_isomorphic e', fun h => h.of_isomorphic e'.symm⟩

section Tower

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In the lattice of a tower the property is a projection of trace `τ`. -/
theorem hasUnitProjection_lattice_iff (hJ : IsJonesTower N M T e tr) (i : ℕ) :
    HasUnitProjection (lattice hJ) i ↔ ∃ p ∈ relativeCommutant (T i) (T (i + 2)),
      IsStarProjection p ∧ p ≠ e (i + 1) ∧ tr p = tr (e 1) := by
  have h := hJ.isAlgebraic
  have key : ∀ y : (lattice hJ).alg i (i + 1 + 1),
      ((lattice hJ).condR i i ((lattice hJ).condR i (i + 1) y) : relativeCommutantUnion T) =
        tr (y : relativeCommutantUnion T) • 1 := fun y => by
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (((lattice hJ).alg_eq_bot i i le_rfl).le
      ((lattice hJ).condR i i ((lattice hJ).condR i (i + 1) y)).2)
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h1 := tr_lattice_condR_mul hJ i i ((lattice hJ).condR i (i + 1) y) (z := 1) (one_mem _)
    have h2 := tr_lattice_condR_mul hJ i (i + 1) y (z := 1) (one_mem _)
    rw [mul_one, mul_one] at h1 h2
    rw [h2, ← hc] at h1
    change tr (c • (1 : B)) = _ at h1
    rw [map_smul, h.tr_one, smul_eq_mul, mul_one] at h1
    rw [← hc, h1]
  constructor
  · rintro ⟨p, q, hp, hq, hne, hE⟩
    have hq' : ((q : relativeCommutantUnion T) : B) = e (i + 1) := congrArg Subtype.val hq
    refine ⟨((p : relativeCommutantUnion T) : B), (mem_lattice_alg hJ).1 p.2,
      hp.map (StarSubalgebra.subtype _),
      fun h' => hne (Subtype.ext (Subtype.ext (h'.trans hq'.symm))), ?_⟩
    have e1 := congrArg (fun z : (lattice hJ).alg i i => tr ((z : relativeCommutantUnion T) : B)) hE
    simp only [key] at e1
    rw [← h.tr_e i, ← hq']
    simpa [map_smul, h.tr_one] using e1
  · rintro ⟨p, hp, hpp, hne, htp⟩
    have hmem := fun {y : B} (hy : y ∈ relativeCommutant (T i) (T (i + 2))) =>
      (mem_lattice_alg hJ (x := ⟨y, relativeCommutant_le_iSup h i (i + 2) hy⟩)).2 hy
    refine ⟨⟨_, hmem hp⟩, ⟨_, hmem (e_succ_mem_relativeCommutant h i)⟩,
      ⟨Subtype.ext hpp.isIdempotentElem, Subtype.ext hpp.isSelfAdjoint⟩, rfl,
      fun h' => hne (congrArg (fun z : (lattice hJ).alg i (i + 1 + 1) =>
        ((z : relativeCommutantUnion T) : B)) h'), Subtype.ext ?_⟩
    rw [key, key]
    show tr p • _ = tr (e (i + 1)) • _
    rw [htp, h.tr_e i]

/-- The projection of an intermediate algebra of constant `2 τ` less the Jones projection has
the weight of a Jones projection. -/
theorem exists_unitProjection_of_intermediate (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    {Q₀ : StarSubalgebra ℂ B} {ρ : ℂ} (hQ : Intermediate.IsIntermediate T e tr k Q₀ ρ)
    {f : B} (hf : Intermediate.IsProjection T e tr k Q₀ f) (hρ : ρ = 2 * tr (e 1)) :
    ∃ p ∈ relativeCommutant (T k) (T (k + 2)),
      IsStarProjection p ∧ p ≠ e (k + 1) ∧ tr p = tr (e 1) := by
  obtain ⟨n, a, b, hb, hab⟩ := hQ.exists_basis
  have htf : tr f = ρ := by
    have h1 := hf.tr_mul h hb hab (one_mem (T (k + 1)))
    rwa [one_mul, h.tr_one, mul_one] at h1
  refine ⟨f - e (k + 1), mem_relativeCommutant_iff.2
    ⟨sub_mem hf.mem (h.e_mem k), fun s hs => ?_⟩,
    (h.e_isStarProjection k).sub_of_mul_eq_right (hf.isStarProjection h hb) (hf.mul_e h hb),
    fun h' => ?_, ?_⟩
  · rw [mul_sub, sub_mul, hf.commute h hb (hb.le_left hs), h.e_commute k hs]
  · have h1 := congrArg tr h'
    rw [map_sub, htf, h.tr_e k, hρ, two_mul, add_sub_cancel_right] at h1
    have h2 : tr ((f - e (k + 1)) * e (k + 1)) = tr (e 1) := by
      rw [h', h.e_mul_self k, h.tr_e k]
    rw [sub_mul, hf.mul_e h hb, h.e_mul_self k, sub_self, map_zero] at h2
    exact h.tau_ne_zero h2.symm
  · rw [map_sub, htf, h.tr_e k, hρ, two_mul, add_sub_cancel_right]

end Tower

/-- An intermediate factor of index `2` at the bottom gives the projection in `A 0 2`. -/
theorem hasUnitProjection_zero_of_intermediate {R : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hR : R.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNR : N ≤ R) (hRM : R ≤ M) {s : ℝ}
    (hs : 0 < s) (hNR2 : jonesIndex N R = 2) (hidx : jonesIndex R M = ENNReal.ofReal s)
    (hG : IsStandardInvariant N M G) : HasUnitProjection G 0 := by
  have hb : jonesIndex N R = ENNReal.ofReal (√2 ^ 2) := by
    rw [hNR2, Real.sq_sqrt two_pos.le]; norm_num
  rw [← Real.sq_sqrt hs.le] at hidx
  obtain ⟨B, _, _, _, _, T, e, tr, Q, f, hJ, hI⟩ := Intermediate.exists_tower hN hR hM hNR hRM
    (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 two_pos) hb hidx
  obtain ⟨ρ, hseq, hρ⟩ := Intermediate.exists_isSequence_of_isIntermediateTower hR
    (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 two_pos) hb hidx hJ hI
  have h1 := (hasUnitProjection_lattice_iff hJ 0).2
    (exists_unitProjection_of_intermediate hJ.isAlgebraic (hseq.intermediate 0) (hseq.projection 0)
      (by
        rw [hρ 0, if_pos (by decide : Even 0), Intermediate.tr_e_one_eq hR hNR hRM hb hidx hJ,
          mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt two_pos.le]
        push_cast
        field_simp))
  exact h1.of_isomorphic (standardInvariant_isomorphic
    (isStandardInvariant_towerLattice.{u, u} hJ) hG)

/-- **A projection in `A 1 3` gives a symmetry.** An automorphism of `M` other than the identity
fixes `N` pointwise. -/
theorem exists_symmetry_of_hasUnitProjection (hirr : IsIrreducible N M)
    (hG : IsStandardInvariant N M G) (h : HasUnitProjection G 1) :
    ∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra,
      (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → θ x = x) ∧ ∃ x, θ x ≠ x := by
  obtain ⟨hN, hM, hfin⟩ : N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ jonesIndex N M ≠ ⊤ := by
    obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := id hG
    exact ⟨hT.isIIOneFactor_fst, hT.isIIOneFactor_snd, hT.index_ne_top⟩
  obtain ⟨L, e, tr, hJ, rfl, rfl, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hirr.1 hfin
  obtain ⟨p, hp, hpp, hne, htp⟩ := (hasUnitProjection_lattice_iff hJ 1).1
    (h.of_isomorphic (standardInvariant_isomorphic hG
      (isStandardInvariant_towerLattice.{u, u} hJ)))
  have hsc := Normalizer.exists_eq_smul_one_of_commute hirr
  have hirr2 : IsIrreducible (L 1) (L 2) :=
    ⟨hJ.isAlgebraic.mono 1, fun x hx hc =>
      exists_eq_smul_one_level_two hJ.isAlgebraic hsc hx (VonNeumannAlgebra.mem_commutant_iff.1 hc)⟩
  obtain ⟨m, hm, hmp⟩ := Normalizer.exists_isNormalizing_of_tr_eq (L := fun k => L (k + 1))
    (Tower.isAlgebraicJonesTower_succ hJ.isAlgebraic) (hfac 3).1 (htr 3) hirr2 hp hpp
    (htp.trans (hJ.isAlgebraic.tr_e 1).symm)
  refine exists_symmetry_of_isNormalizing hJ.isAlgebraic hsc hm fun hm1 => hne ?_
  rw [← hmp]
  show m * e 2 * star m = e 2
  rw [← hJ.isAlgebraic.e_commute 1 hm1, mul_assoc, hm.coisometry, mul_one]

end FarTopology.Subfactor
