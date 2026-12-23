import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.Uniqueness
import Canon.Other.Proofs.Lemmas.Subfactor.Multiplicative
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Generating
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.LatticeEquiv
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelCover
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelExistence
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelPacking
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelProperties
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower

/-!
# The classification of strongly amenable subfactors by the standard invariant

A tunnel of a strongly amenable subfactor of hyperfinite II₁ factors is an amenable tunnel, and an
isomorphism of standard invariants identifies the relative commutants of two such tunnels.
Hence the subfactors are conjugate.

## Main results

* `Canon.Subfactor.exists_isAmenableTunnel`
* `Canon.Subfactor.areConjugate_of_isIsomorphic`
-/

noncomputable section

open scoped ENNReal

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra PopaClassification

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

theorem IsStronglyAmenable.isExtremal {N : Subfactor M} (h : N.IsStronglyAmenable) :
    N.IsExtremal :=
  let ⟨_, _, hf, T, hT, _⟩ := h
  IsAmenable.isExtremal ⟨hf, T, hT⟩

/-- A strongly amenable subfactor of index other than `1` has an amenable tunnel. -/
theorem exists_isAmenableTunnel (N : Subfactor M) (hs : N.IsStronglyAmenable) (h1 : N.index ≠ 1) :
    ∃ (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ), IsAmenableTunnel S e lam ∧ S 1 = N := by
  obtain ⟨S, e, lam, h, hS, -⟩ := exists_isTunnel N hs.2.2.1 h1
  subst hS
  exact ⟨S, e, lam,
    { toIsTunnel := h
      approx := h.exists_matrix_approx hs.1 hs.2.1
      frame := h.exists_frame hs.2.2.1 hs.isExtremal
      cover := h.exists_cover hs
      packing := h.exists_packing hs
      small := h.exists_small }, rfl⟩

namespace PopaClassification

variable {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q] [IIOneFactor Q]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ} {S' : ℕ → Subfactor Q} {e' : ℕ → Q} {lam' : ℝ}

theorem mem_subfactor_one_iff {n : ℕ} (x : relComm S 0 n) :
    (x : M) ∈ S 1 ↔ (x : M) ∈ relComm S 1 n := by
  rw [mem_relComm_iff]
  exact ⟨fun h => ⟨h, (mem_relComm_iff.1 x.2).2⟩, fun h => h.1⟩

/-- Composing two anti-embeddings with an isomorphism of their images gives an isomorphism. -/
theorem exists_equiv_of_antiEmbedding {A A' U U' : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A'] [Ring U] [StarRing U]
    [Algebra ℂ U] [StarModule ℂ U] [Ring U'] [StarRing U'] [Algebra ℂ U'] [StarModule ℂ U']
    {R : StarSubalgebra ℂ U} {R' : StarSubalgebra ℂ U'} (f : A →ₗ[ℂ] U) (f' : A' →ₗ[ℂ] U')
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hmul : ∀ x y, f (x * y) = f y * f x) (hmul' : ∀ x y, f' (x * y) = f' y * f' x)
    (hstar : ∀ x, f (star x) = star (f x)) (hstar' : ∀ x, f' (star x) = star (f' x))
    (hR : Set.range f = (R : Set U)) (hR' : Set.range f' = (R' : Set U')) (ψ : R ≃⋆ₐ[ℂ] R') :
    ∃ g : A ≃⋆ₐ[ℂ] A', ∀ (x : A) (z : R), (z : U) = f x → f' (g x) = (ψ z : U') := by
  have hmem : ∀ x, f x ∈ R := fun x => hR.subset ⟨x, rfl⟩
  have hlift : ∀ x, ∃ y, f' y = (ψ ⟨f x, hmem x⟩ : U') := fun x => hR'.symm.subset (ψ _).2
  choose g hg using hlift
  have hgu : ∀ x y, f' y = (ψ ⟨f x, hmem x⟩ : U') → g x = y := fun x y h =>
    hf' ((hg x).trans h.symm)
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y => hgu _ _ <| by
    rw [map_add, hg, hg, ← AddMemClass.coe_add, ← map_add]
    exact congrArg _ (congrArg ψ (Subtype.ext (map_add f x y).symm))
  have hsmul : ∀ (c : ℂ) x, g (c • x) = c • g x := fun c x => hgu _ _ <| by
    rw [map_smul, hg, ← SetLike.val_smul, ← map_smul]
    exact congrArg _ (congrArg ψ (Subtype.ext (map_smul f c x).symm))
  have hgmul : ∀ x y, g (x * y) = g x * g y := fun x y => hgu _ _ <| by
    rw [hmul', hg, hg, ← MulMemClass.coe_mul, ← map_mul]
    exact congrArg _ (congrArg ψ (Subtype.ext (hmul x y).symm))
  have hgstar : ∀ x, g (star x) = star (g x) := fun x => hgu _ _ <| by
    rw [hstar', hg, ← StarMemClass.coe_star, ← map_star]
    exact congrArg _ (congrArg ψ (Subtype.ext (hstar x).symm))
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy => hf ?_, fun y => ?_⟩
    · exact congrArg Subtype.val (EquivLike.injective ψ (Subtype.ext
        ((hg x).symm.trans ((congrArg f' hxy).trans (hg y)))))
    · obtain ⟨z, hz⟩ := EquivLike.surjective ψ ⟨f' y, hR'.subset ⟨y, rfl⟩⟩
      obtain ⟨x, hx⟩ := hR.symm.subset z.2
      refine ⟨x, hgu x y ?_⟩
      rw [show (⟨f x, hmem x⟩ : R) = z from Subtype.ext hx, hz]
  exact ⟨{ Equiv.ofBijective g hbij with
      map_mul' := hgmul
      map_add' := hadd
      map_star' := hgstar
      map_smul' := hsmul }, fun x z hz => (hg x).trans (congrArg (fun z => (ψ z : U'))
        (Subtype.ext hz.symm))⟩

/-- Tunnels whose towers have identified regions have identified relative commutants. -/
theorem exists_relCommEquiv {T : (S 1).JonesTower} {T' : (S' 1).JonesTower}
    (f : ∀ n, relComm S 0 n →ₗ[ℂ] T.Union) (f' : ∀ n, relComm S' 0 n →ₗ[ℂ] T'.Union)
    (hf : ∀ n, Function.Injective (f n)) (hf' : ∀ n, Function.Injective (f' n))
    (hmul : ∀ n x y, f n (x * y) = f n y * f n x) (hmul' : ∀ n x y, f' n (x * y) = f' n y * f' n x)
    (hstar : ∀ n x, f n (star x) = star (f n x)) (hstar' : ∀ n x, f' n (star x) = star (f' n x))
    (htr : ∀ n x, T.unionTr (f n x) = tr (x : M)) (htr' : ∀ n x, T'.unionTr (f' n x) = tr (x : Q))
    (hc : ∀ n (x : relComm S 0 n) (y : relComm S 0 (n + 1)), (x : M) = y → f (n + 1) y = f n x)
    (hc' : ∀ n (x : relComm S' 0 n) (y : relComm S' 0 (n + 1)), (x : Q) = y →
      f' (n + 1) y = f' n x)
    (hreg : ∀ n a, a ≤ n → f n '' {x | (x : M) ∈ relComm S a n} =
      (T.commutantRegion (a + 1) (n + 1) : Set T.Union))
    (hreg' : ∀ n a, a ≤ n → f' n '' {x | (x : Q) ∈ relComm S' a n} =
      (T'.commutantRegion (a + 1) (n + 1) : Set T'.Union))
    (hS' : ∀ n, (relComm S' 0 n : Set Q) ⊆ relComm S' 0 (n + 1))
    (ψ : ∀ n, T.commutantRegion 1 (n + 1) ≃⋆ₐ[ℂ] T'.commutantRegion 1 (n + 1))
    (hψtr : ∀ n x, T'.unionTr (ψ n x : T'.Union) = T.unionTr (x : T.Union))
    (hψc : ∀ n (x : T.commutantRegion 1 (n + 1)) (y : T.commutantRegion 1 (n + 1 + 1)),
      (x : T.Union) = y → (ψ (n + 1) y : T'.Union) = ψ n x)
    (hψs : ∀ n, 1 ≤ n → ∀ x : T.commutantRegion 1 (n + 1),
      (ψ n x : T'.Union) ∈ T'.commutantRegion 2 (n + 1) ↔
        (x : T.Union) ∈ T.commutantRegion 2 (n + 1)) :
    ∃ g : ∀ n, relComm S 0 n ≃⋆ₐ[ℂ] relComm S' 0 n, (∀ n x, tr (g n x : Q) = tr (x : M)) ∧
      (∀ n (x : relComm S 0 n) (y : relComm S 0 (n + 1)), (x : M) = y →
        (g (n + 1) y : Q) = g n x) ∧
      ∀ n, 1 ≤ n → ∀ x : relComm S 0 n, (g n x : Q) ∈ S' 1 ↔ (x : M) ∈ S 1 := by
  have hrange : ∀ n, Set.range (f n) = (T.commutantRegion 1 (n + 1) : Set T.Union) := fun n => by
    rw [← hreg n 0 (Nat.zero_le n), ← Set.image_univ]
    exact congrArg _ (Set.eq_univ_of_forall fun x => x.2).symm
  have hrange' : ∀ n, Set.range (f' n) = (T'.commutantRegion 1 (n + 1) : Set
      T'.Union) := fun n => by
    rw [← hreg' n 0 (Nat.zero_le n), ← Set.image_univ]
    exact congrArg _ (Set.eq_univ_of_forall fun x => x.2).symm
  choose g hg using fun n => exists_equiv_of_antiEmbedding (f n) (f' n) (hf n) (hf' n) (hmul n)
    (hmul' n) (hstar n) (hstar' n) (hrange n) (hrange' n) (ψ n)
  have hmem : ∀ n x, f n x ∈ T.commutantRegion 1 (n + 1) := fun n x => (hrange n).subset ⟨x, rfl⟩
  refine ⟨g, fun n x => ?_, fun n x y hxy => ?_, fun n hn x => ?_⟩
  · rw [← htr', hg n x ⟨f n x, hmem n x⟩ rfl, hψtr, htr]
  · have h1 : g (n + 1) y = ⟨g n x, hS' n (g n x).2⟩ := hf' (n + 1) <| by
      rw [hc' n (g n x) ⟨g n x, hS' n (g n x).2⟩ rfl, hg n x ⟨f n x, hmem n x⟩ rfl,
        hg (n + 1) y ⟨f (n + 1) y, hmem (n + 1) y⟩ rfl]
      exact hψc n _ _ (hc n x y hxy).symm
    exact congrArg Subtype.val h1
  · rw [mem_subfactor_one_iff, mem_subfactor_one_iff]
    have h1 : (g n x : Q) ∈ relComm S' 1 n ↔
        f' n (g n x) ∈ T'.commutantRegion 2 (n + 1) := by
      rw [← SetLike.mem_coe (p := T'.commutantRegion 2 (n + 1)), ← hreg' n 1 hn,
        (hf' n).mem_set_image]
      exact Iff.rfl
    have h2 : (x : M) ∈ relComm S 1 n ↔ f n x ∈ T.commutantRegion 2 (n + 1) := by
      rw [← SetLike.mem_coe (p := T.commutantRegion 2 (n + 1)), ← hreg n 1 hn,
        (hf n).mem_set_image]
      exact Iff.rfl
    rw [h1, h2, hg n x ⟨f n x, hmem n x⟩ rfl]
    exact hψs n hn _

end PopaClassification

/-- The parameter of a standard λ-lattice is the trace of its first projection. -/
theorem StandardLambdaLattice.IsIsomorphic.lam_eq {L L' : StandardLambdaLattice}
    (h : L.IsIsomorphic L') : L.lam = L'.lam := by
  obtain ⟨φ, -, hp, htr⟩ := h
  have key : ∀ K : StandardLambdaLattice, K.tr (K.proj 0) = (K.lam : ℂ) := fun K => by
    have h1 := K.tr_mul_proj_right 0 1 (one_mem _)
    rwa [one_mul, K.tr_one, mul_one] at h1
  have := htr (L.proj 0)
  rw [hp, key, key] at this
  exact_mod_cast this.symm

/-- Strongly amenable subfactors with isomorphic standard invariants are conjugate: the hard
implication in the classification by standard invariants. -/
theorem areConjugate_of_isIsomorphic {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] {N : Subfactor M} {P : Subfactor Q} (hM : IsHyperfinite M)
    (hQ : IsHyperfinite Q) (hNs : N.IsStronglyAmenable) (hPs : P.IsStronglyAmenable)
    {L L' : StandardLambdaLattice} (hL : N.IsStandardInvariant L) (hL' : P.IsStandardInvariant L')
    (hiso : L.IsIsomorphic L') : N.AreConjugate P := by
  obtain ⟨T, hT⟩ := hL
  obtain ⟨T', hT'⟩ := hL'
  have hind : N.index = P.index := by rw [hT.1, hT'.1, hiso.lam_eq]
  by_cases h1 : N.index = 1
  · obtain ⟨θ, -⟩ := exists_starAlgEquiv_of_isHyperfinite hM hQ
    have hN : ∀ x, x ∈ N := (index_eq_one_iff N).1 h1
    have hP : ∀ x, x ∈ P := (index_eq_one_iff P).1 (hind ▸ h1)
    exact ⟨θ, Set.ext fun y => ⟨fun _ => hP y, fun _ => ⟨θ.symm y, hN _, θ.apply_symm_apply y⟩⟩⟩
  obtain ⟨S, e, lam, h, rfl⟩ := exists_isAmenableTunnel N hNs h1
  obtain ⟨S', e', lam', h', rfl⟩ := exists_isAmenableTunnel P hPs (hind ▸ h1)
  obtain ⟨f, hf, -, hmul, hstar, htr, hc, hreg, -⟩ :=
    h.toIsTunnel.exists_regionMap hNs.2.2.1 hNs.isExtremal T
  obtain ⟨f', hf', -, hmul', hstar', htr', hc', hreg', -⟩ :=
    h'.toIsTunnel.exists_regionMap hPs.2.2.1 hPs.isExtremal T'
  obtain ⟨ψ, hψtr, hψc, hψs⟩ := JonesTower.exists_regionEquiv hT hT' hiso
  obtain ⟨g, hgtr, hgc, hgs⟩ := exists_relCommEquiv f f' hf hf' hmul hmul' hstar hstar' htr htr'
    hc hc' (fun n a ha => hreg n a n ha le_rfl) (fun n a ha => hreg' n a n ha le_rfl)
    (fun n x hx => by
      rw [SetLike.mem_coe, mem_relComm_iff] at hx ⊢
      exact ⟨hx.1, fun y hy => hx.2 y (h'.antitone n hy)⟩) ψ hψtr hψc hψs
  exact areConjugate_of_relCommEquiv h h' hM hQ g hgtr hgc hgs

end Canon.Subfactor

end
