import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenUnitary
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.FiniteClasses
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.LongExclusionCategory
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.PairWordPair
import Canon.Lemmas.Subfactor.SchurSemisimple
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Subfactor.Witnesses.EvenBimodFusion

/-!
# The composite alternative for subfactors

A subfactor of finite index with finitely many classes of simple even bimodules has a
pseudo-unitary fusion category of even bimodules. So for a pair `g`, `τ` of even bimodules with
word data either no two alternating words coincide or the first coincidence is at most three.

## Main results

* `FarTopology.Subfactor.isFusion_evenBimod_of_finite_simpleClass`: fusion.
* `FarTopology.Subfactor.squaredNorm_eq_FPdim_sq_of_subfactor`: the squared norms.
* `FarTopology.Subfactor.exists_wordData_coincidence_le_three`: the alternative.
* `FarTopology.Subfactor.exists_wordData_of_isCompositePair`: the alternative for composite pairs.
-/

open CategoryTheory MonoidalCategory Module TensorCat
open _root_.Subfactor

noncomputable section

universe u

namespace FarTopology.Subfactor

attribute [local instance] Abelian.hasFiniteBiproducts

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H)

/-- The copy of `N` inside the algebra `M`. -/
abbrev subalgebraIn : Subalgebra ℂ ↥M.toSubalgebra :=
  Subalgebra.comap M.toSubalgebra.val N.toSubalgebra

/-- The data of a subfactor of finite index used for its even bimodules: a trace, the expectation
with a dual basis, the ranked semisimple tensor powers and the trivial centre of `N`. -/
theorem exists_evenData (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (τ₀ : (H →L[ℂ] H) → ℂ) (tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ)
      (E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra) (n : ℕ) (b bs : Fin n → ↥M.toSubalgebra) (r : ℝ),
      M.IsTrace τ₀ ∧ (∀ x : ↥M.toSubalgebra, tr x = τ₀ x) ∧ r ≠ 0 ∧
      (∀ x, E x ∈ (subalgebraIn N M)) ∧ (∀ a ∈ (subalgebraIn N M), ∀ x, E (a * x) = a * E x) ∧
      (∀ a ∈ (subalgebraIn N M), ∀ x, E (x * a) = E x * a) ∧ (∀ x, ∑ j, b j * E (bs j * x) = x) ∧
      (∀ x, ∑ j, E (x * b j) * bs j = x) ∧
      ∑ j, b j * bs j = (r : ℂ) • (1 : ↥M.toSubalgebra) ∧
      (∀ x y, tr (x * y) = tr (y * x)) ∧ (∀ x, tr (E x) = tr x) ∧ tr 1 = 1 ∧
      (∀ k : ℕ, IsRankedSemisimple (subalgebraIn N M) le_rfl
        (TensorPowerSucc.traceRestrict (subalgebraIn N M) tr)
        (TensorPowerSucc (subalgebraIn N M) k)) ∧
      (∀ z : ↥(subalgebraIn N M), (∀ a : ↥(subalgebraIn N M), a * z = z * a) →
        ∃ c : ℂ, z = c • (1 : ↥(subalgebraIn N M))) ∧
      Nontrivial ↥M.toSubalgebra := by
  obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, -, hr, -, hbr₀, E, b, bs, tr, hE, hbc, hbsc, htrτ,
    hEN, hEl, hEr, hb, hbs, hbr, htr, htrE⟩ := exists_algebraic_data N M hN hM hNM hfin
  have : Nontrivial H := nontrivial_of_isTrace hτ
  have : IsSimpleRing ↥M.toSubalgebra := hM.isSimpleRing
  refine ⟨τ, tr, E, n, b, bs, r, hτ, htrτ, hr.ne', hEN, hEl, hEr, hb, hbs, hbr, htr, htrE,
    (htrτ 1).trans hτ.map_one, fun k => ?_, fun z hz => ?_, inferInstance⟩
  · exact isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
      (N' := subalgebraIn N M) hN.1 hτ
      hPP.isConditionalExpectation.2.1 hPP.isConditionalExpectation.2.2 hPP.isQuasiBasis hbr₀
      hr.ne' Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hNM hx⟩, rfl⟩) hEr hEN b bs
      hb hE hbc hbsc tr htrτ k
  · have hcomm : ((z : ↥M.toSubalgebra) : H →L[ℂ] H) ∈ N.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      exact congrArg (fun w : ↥(subalgebraIn N M) => ((w : ↥M.toSubalgebra) : H →L[ℂ] H))
        (hz ⟨⟨g, hNM hg⟩, hg⟩)
    obtain ⟨c, hcz⟩ := hN.1 _ z.2 hcomm
    exact ⟨c, Subtype.ext (Subtype.ext hcz)⟩

/-- For factors of type II₁ with finite index and finitely many simple even bimodules, the even
bimodules form a fusion category. -/
theorem isFusion_evenBimod_of_finite_simpleClass (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    [Finite (SimpleClass (EvenBimod (subalgebraIn N M)))] :
    IsFusion ℂ (EvenBimod (subalgebraIn N M)) := by
  obtain ⟨-, tr, E, n, b, bs, r, -, -, hr, hEN, hEl, hEr, hb, hbs, hbr, -, -, -, hX, hc, _⟩ :=
    exists_evenData N M hN hM hNM hfin
  obtain ⟨hNN, hNT, -, -⟩ := TensorPowerSucc.isSchurSemisimple_of_forall_isRankedSemisimple hEN b
    bs hb hbs (Complex.ofReal_ne_zero.2 hr) hbr hX
  exact isFusion_evenBimod_of_isFiniteDepth N M hN hM hNM hfin
    (isFiniteDepth_of_finite_simpleClass hEN hEl hEr b bs hb hbs hNN hNT hc)

/-- **The even bimodules of a subfactor are pseudo-unitary.** -/
theorem squaredNorm_eq_FPdim_sq_of_subfactor (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    [RightRigidCategory (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))]
    [IsFusion ℂ (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))]
    (a : EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) [Simple a] :
    squaredNorm ℂ a = (FPdim a : ℂ) ^ 2 := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, hE₀star, -, -, -, E, b, bs, tr, hE, hbc, hbsc, -, hEN, -, hEr,
    hb, -, -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : StarModule ℂ ↥M.toSubalgebra :=
    starModule_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥M.toSubalgebra :=
    isStarDefinite_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have hEstar : ∀ x : ↥M.toSubalgebra, E (star x) = star (E x) := fun x =>
    Subtype.ext ((hE (star x)).trans ((hE₀star x x.2).trans (congrArg star (hE x).symm)))
  have hbstar : ∀ j, bs j = star (b j) := fun j =>
    Subtype.ext ((hbsc j).trans (congrArg star (hbc j).symm))
  exact squaredNorm_evenBimod_eq_FPdim_sq
    (N := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (fun a ha => star_mem (s := N) ha) hEN hEr hEstar b
    (fun x => by simpa only [hbstar] using hb x) a


/-- **The composite alternative.** For a subfactor of finite index with the algebraic data of a
trace, an expectation with a dual basis and ranked semisimple tensor powers, whose even bimodules
are generated by a pair `g`, `τ`, either no two alternating words coincide or the first
coincidence is at most three. -/
theorem exists_wordData_coincidence_le_three (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    {E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra} (hEN : ∀ x, E x ∈ (subalgebraIn N M))
    (hEl : ∀ a ∈ subalgebraIn N M, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ subalgebraIn N M, ∀ x, E (x * a) = E x * a)
    {ι : Type*} [Fintype ι] (b bs : ι → ↥M.toSubalgebra)
    (hb : ∀ x, ∑ j, b j * E (bs j * x) = x) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    {tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ} (htr : ∀ x y, tr (x * y) = tr (y * x))
    (htrE : ∀ x, tr (E x) = tr x) (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple (subalgebraIn N M) le_rfl
      (TensorPowerSucc.traceRestrict (subalgebraIn N M) tr)
      (TensorPowerSucc (subalgebraIn N M) k))
    {g τ : EvenBimod (subalgebraIn N M)} (h : IsWordPair tr g τ) :
    ∃ W : WordData (SimpleClass (EvenBimod (subalgebraIn N M))), IsWordDataOf tr g τ W ∧
      ((∀ k, W.NoCoincidence k) ∨
        ∃ k, k + 1 ≤ 3 ∧ W.NoCoincidence (k + 1) ∧ W.a (2 * (k + 1)) = W.b (2 * (k + 1))) := by
  obtain ⟨-, tr₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc, _⟩ :=
    exists_evenData N M hN hM hNM hfin
  obtain ⟨W, hW⟩ := exists_wordData_evenBimod hEN hEl hEr b bs hb hbs tr htr htrE htr1 hc hX h
  refine ⟨W, hW, ?_⟩
  by_cases hall : ∀ k, W.NoCoincidence k
  · exact Or.inl hall
  have hex : ∃ m, W.a (2 * (m + 1)) = W.b (2 * (m + 1)) := by
    by_contra hno
    push Not at hno
    exact hall fun k m hm1 _ => by simpa [Nat.sub_add_cancel hm1] using hno (m - 1)
  classical
  have heq := Nat.find_spec hex
  have hk : W.NoCoincidence (Nat.find hex + 1) := fun m hm1 hm2 hm =>
    Nat.find_min hex (m := m - 1) (by omega) (by rwa [Nat.sub_add_cancel hm1])
  refine Or.inr ⟨Nat.find hex, ?_, hk, heq⟩
  have := finite_of_coincidence W hk heq
  have : IsFusion ℂ (EvenBimod (subalgebraIn N M)) :=
    isFusion_evenBimod_of_finite_simpleClass N M hN hM hNM hfin
  let : RigidCategory (EvenBimod (subalgebraIn N M)) :=
    IsMultitensor.rigidCategory ℂ (EvenBimod (subalgebraIn N M))
  have := Fintype.ofFinite (SimpleClass (EvenBimod (subalgebraIn N M)))
  have := h.simple_g
  have := h.simple_τ
  have : Simple (𝟙_ (EvenBimod (subalgebraIn N M))) :=
    IsFusion.simple_unit ℂ _
  have : MonoidalPreadditive (EvenBimod (subalgebraIn N M)) :=
    IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ (EvenBimod (subalgebraIn N M)) :=
    IsMultitensor.monoidalLinear
  have hd : ∀ a, W.d a = FPdim a.out := fun a => by
    refine (FPdim_out_eq_of_mul_eq_sum ℂ W.d W.d_pos ?_ (fun x y => ?_) a).symm
    · obtain ⟨e⟩ := hW.e_iso
      obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := EvenBimod (subalgebraIn N M))
      rw [← SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e'.symm⟩, W.d_e]
    · rw [hW.d_eq, hW.d_eq, ← rightRank_tensor hEN hEl hEr b bs hb hbs tr htr htrE hc htr1 hX
        x.out.property y.out.property]
      refine (rightRank_eq_sum_classVec tr htr hX (x.out ⊗ y.out)).trans ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.sum_congr rfl fun z _ => by rw [classVec_tensor_apply, hW.d_eq]
  have hone : ∀ {X : EvenBimod (subalgebraIn N M)}
      {c : SimpleClass (EvenBimod (subalgebraIn N M))}, (c.out ≅ X) →
      classVec X = Finsupp.single c 1 := fun e => by
    rw [classVec_congr e.symm, classVec_simple, SimpleClass.mk_out]
  obtain ⟨ee⟩ := hW.e_iso
  refine coincidence_le_three g τ W ?_ (fun a => hone (hW.G_iso a).some)
    (fun a => hone (hW.Rg_iso a).some) (fun a => ?_) hd (funext fun a => ?_)
    (fun a => squaredNorm_eq_FPdim_sq_of_subfactor N M hN hM hNM hfin a.out) hk heq
  · obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ (EvenBimod (subalgebraIn N M)))
    exact SimpleClass.eq_of_nonempty_out_iso ⟨ee ≪≫ e1.symm⟩
  · ext c
    rw [classVec_apply, hW.T_eq]
  · obtain ⟨p⟩ := hW.star_dual a
    conv_rhs => rw [← SimpleClass.mk_out a]
    rw [dualClass_mk a.out (W.star a).out (p := p), SimpleClass.mk_out]

/-- **The composite alternative for a composite pair.** The word data of a composite pair of even
bimodules of a subfactor either have no coincidence or a first coincidence at most three. -/
theorem exists_wordData_of_isCompositePair (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    {E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra} (hEN : ∀ x, E x ∈ (subalgebraIn N M))
    (hEl : ∀ a ∈ subalgebraIn N M, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ subalgebraIn N M, ∀ x, E (x * a) = E x * a)
    {ι : Type*} [Fintype ι] (b bs : ι → ↥M.toSubalgebra)
    (hb : ∀ x, ∑ j, b j * E (bs j * x) = x) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    {tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ} (htr : ∀ x y, tr (x * y) = tr (y * x))
    (htrE : ∀ x, tr (E x) = tr x) (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple (subalgebraIn N M) le_rfl
      (TensorPowerSucc.traceRestrict (subalgebraIn N M) tr)
      (TensorPowerSucc (subalgebraIn N M) k))
    {Mo T g τ : BimodCatB ℂ ↥(subalgebraIn N M)}
    (h : IsCompositePair ℂ (IsEvenBimodule (subalgebraIn N M))
      (rightRank (TensorPowerSucc.traceRestrict (subalgebraIn N M) tr))
      Real.goldenRatio Mo T g τ) :
    ∃ W : WordData (SimpleClass (EvenBimod (subalgebraIn N M))),
      IsWordDataOf tr (⟨g, h.selfAdjoint_g.prop⟩ : EvenBimod (subalgebraIn N M))
          ⟨τ, h.selfAdjoint_tau.prop⟩ W ∧
      ((∀ k, W.NoCoincidence k) ∨
        ∃ k, k + 1 ≤ 3 ∧ W.NoCoincidence (k + 1) ∧ W.a (2 * (k + 1)) = W.b (2 * (k + 1))) := by
  obtain ⟨-, tr₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc, _⟩ :=
    exists_evenData N M hN hM hNM hfin
  exact exists_wordData_coincidence_le_three N M hN hM hNM hfin hEN hEl hEr b bs hb hbs htr htrE
    htr1 hX (h.isWordPair hEN hEl hEr b bs hb hbs tr hc
      (TensorPowerSucc.isSchurSemisimple_of_isRankedSemisimple hX))

end FarTopology.Subfactor
