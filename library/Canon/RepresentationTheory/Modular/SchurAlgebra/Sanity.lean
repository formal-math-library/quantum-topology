import Canon.RepresentationTheory.Modular.SchurAlgebra
import Canon.RepresentationTheory.Modular.Block
import Canon.RepresentationTheory.Modular.SymmetricGroup
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
import Mathlib.CategoryTheory.Monoidal.Functor.Types
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

open CategoryTheory Limits ZeroObject

namespace SchurAlgebra.Sanity

/-- `ρ = (2, 1, 0)` for `N = 3`. -/
theorem rho_three : rho 3 = ![2, 1, 0] := by
  funext i; fin_cases i <;> rfl

/-- `ρ ∈ Λ⁺(4, C(4,2)) = Λ⁺(4, 6)`. -/
theorem rho_four_mem_dominantWeights : rho 4 ∈ dominantWeights 4 6 := by
  refine ⟨fun a b hab => ?_, fun i => ?_, ?_⟩
  · have : (a : ℕ) ≤ b := hab
    simp only [rho]; omega
  · have := i.isLt
    simp only [rho]; omega
  · decide

/-- `st = (p-1)ρ = (8, 4, 0)` for `p = 5`, `N = 3`. -/
theorem steinbergWeight_five_three : steinbergWeight 5 3 = ![8, 4, 0] := by
  funext i; fin_cases i <;> rfl

/-- The 3-cycle `x = (0 1)(1 2)` (`0 ↦ 1 ↦ 2 ↦ 0`) sends `(1, 2, 3)` to `(3, 1, 2)`:
`(x w)ᵢ = w_{x⁻¹ i}`. -/
theorem permuteWeight_threeCycle :
    permuteWeight (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ![1, 2, 3] = ![3, 1, 2] := by
  funext i; fin_cases i <;> decide

/-- `permuteWeight` is the smul of Mathlib's `arrowAction` of `Sₙ` on `Fin N → ℤ`. -/
theorem permuteWeight_eq_arrowAction_smul {N : ℕ} (x : Equiv.Perm (Fin N)) (w : Fin N → ℤ) :
    permuteWeight x w =
      (letI := arrowAction (G := Equiv.Perm (Fin N)) (A := Fin N) (B := ℤ); x • w) := rfl

/-- Degenerate: `p = 1` gives `st = 0`. -/
theorem steinbergWeight_one (N : ℕ) : steinbergWeight 1 N = 0 := by
  funext i; simp [steinbergWeight]

/-- At the boundary `p = N = 3`, `st + xρ = (4,2,0) + (1,2,0) = (5,4,0)` is dominant of size
`p·C(N,2) = 9`, for `x = (0 1)`. -/
theorem steinbergWeight_add_permuteWeight_mem :
    steinbergWeight 3 3 + permuteWeight (Equiv.swap 0 1) (rho 3) ∈
      dominantWeights 3 (3 * Nat.choose 3 2) := by
  have h : steinbergWeight 3 3 + permuteWeight (Equiv.swap 0 1) (rho 3) = ![5, 4, 0] := by
    funext i; fin_cases i <;> rfl
  rw [h]
  refine ⟨fun a b hab => ?_, fun i => ?_, by decide⟩
  · have : (a : ℕ) ≤ b := hab
    fin_cases a <;> fin_cases b <;> simp_all
  · fin_cases i <;> decide

/-- `(1,1) ⊴ (2,0)` but not `(2,0) ⊴ (1,1)`. -/
theorem dominates_two_zero_one_one :
    Dominates ![2, 0] ![1, 1] ∧ ¬ Dominates ![1, 1] ![2, 0] := by
  refine ⟨⟨fun j => ?_, by simp [Fin.sum_univ_two]⟩, fun h => ?_⟩
  · rcases j with _ | _ | j <;> simp [Fin.sum_univ_two]
  · have := h.1 1
    simp at this

/-- `Λ⁺(2, 3) ↪ Λ⁺(3, 3)` appends a zero: `(2, 1) ↦ (2, 1, 0)`. -/
theorem padWeight_two_one : (padWeight ![2, 1] : Fin 3 → ℤ) = ![2, 1, 0] := by
  funext i; fin_cases i <;> decide

/-- A position-dependent operator on `k^{I(2,2)}`: keep `e_i` iff the first letter `i 0` is `0`. -/
def firstLetterZero : Module.End ℚ ((Fin 2 → Fin 2) → ℚ) where
  toFun f i := if i 0 = 0 then f i else 0
  map_add' f g := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- `firstLetterZero` does not commute with the place permutation `(0 1)`, so is not in `S(2,2)`. -/
theorem firstLetterZero_not_mem :
    firstLetterZero ∉ Subalgebra.centralizer ℚ (Set.range (permOp ℚ 2 2)) := by
  intro hmem
  have h := LinearMap.congr_fun
    ((Subalgebra.mem_centralizer_iff ℚ).1 hmem _ ⟨Equiv.swap 0 1, rfl⟩) (fun _ => 1)
  have h2 := congrFun h ![1, 0]
  simp [Module.End.mul_apply, permOp, firstLetterZero] at h2

/-- For `N = 1 ≤ N' = 2`, `r = 1`: `ξ = cornerEmbedding 1` fixes `e_(0)` and kills `e_(1)`. -/
theorem cornerEmbedding_one_apply :
    ((cornerEmbedding ℚ 1 (by decide : 1 ≤ 2) 1 : SchurAlgebra ℚ 2 1) :
        Module.End ℚ ((Fin 1 → Fin 2) → ℚ)) (fun _ => 1) ![0] = 1 ∧
      ((cornerEmbedding ℚ 1 (by decide : 1 ≤ 2) 1 : SchurAlgebra ℚ 2 1) :
        Module.End ℚ ((Fin 1 → Fin 2) → ℚ)) (fun _ => 1) ![1] = 0 := by
  constructor <;> simp [cornerEmbedding, extendZero, restrictIdx, Fin.forall_fin_one]

/-- `(1, 2) ∉ Λ⁺(2, 3)`: the entries increase. -/
theorem not_mem_dominantWeights_one_two : ![(1 : ℤ), 2] ∉ dominantWeights 2 3 := by
  rintro ⟨h, -, -⟩
  have := h (show (0 : Fin 2) ≤ 1 by decide)
  simp at this

/-- Degenerate: at `N = N'` the idempotent `ξ = cornerEmbedding 1` is `1`. -/
theorem cornerEmbedding_refl_one (k : Type) [CommRing k] (N r : ℕ) :
    cornerEmbedding k r (le_refl N) 1 = 1 := by
  refine Subtype.ext <| LinearMap.ext fun f => funext fun j => ?_
  simp [cornerEmbedding, extendZero, restrictIdx]

/-- For `N = 1 ≤ N' = 2`, `r = 1`, on the natural module `k^{I(2,1)}`: `f(M) = ξM` contains
`e_(0)` and not `e_(1)`. -/
theorem truncation_natural :
    (Pi.single ![0] 1 : (Fin 1 → Fin 2) → ℚ) ∈ truncation ℚ 1 (by decide : 1 ≤ 2) _ ∧
      (Pi.single ![1] 1 : (Fin 1 → Fin 2) → ℚ) ∉ truncation ℚ 1 (by decide : 1 ≤ 2) _ := by
  constructor
  · show ((cornerEmbedding ℚ 1 (by decide : 1 ≤ 2) 1 : SchurAlgebra ℚ 2 1) :
        Module.End ℚ ((Fin 1 → Fin 2) → ℚ)) (Pi.single ![0] 1) = Pi.single ![0] 1
    funext j
    simp [cornerEmbedding, extendZero, restrictIdx, Fin.forall_fin_one, Pi.single_apply]
    obtain ⟨a, rfl⟩ : ∃ a, j = ![a] := ⟨j 0, funext fun t => by fin_cases t; rfl⟩
    fin_cases a <;> simp; decide
  · intro h
    have h' : ((cornerEmbedding ℚ 1 (by decide : 1 ≤ 2) 1 : SchurAlgebra ℚ 2 1) :
        Module.End ℚ ((Fin 1 → Fin 2) → ℚ)) (Pi.single ![1] 1) = Pi.single ![1] 1 := h
    have := congrFun h' ![1]
    simp [cornerEmbedding, extendZero, restrictIdx, Fin.forall_fin_one] at this

/-- `SchurAlgebra k N r` (on `k^{I(N,r)}`) is Canon's `schurAlgebra k N r` (on `k[I(N,r)]`): an
algebra isomorphism, conjugation by `k[I(N,r)] ≃ (I(N,r) →₀ k) ≃ k^{I(N,r)}`. -/
theorem exists_algEquiv_schurAlgebra (k : Type) [CommRing k] (N r : ℕ) :
    ∃ φ : SchurAlgebra k N r ≃ₐ[k] schurAlgebra k N r, ∀ s : SchurAlgebra k N r,
      ((φ s : schurAlgebra k N r) : Module.End k _) =
        ((MonoidAlgebra.coeffLinearEquiv k).trans
          (Finsupp.linearEquivFunOnFinite k k (Fin r → Fin N))).symm.conjAlgEquiv k
          (s : Module.End k ((Fin r → Fin N) → k)) := by
  set e := (MonoidAlgebra.coeffLinearEquiv k).trans
    (Finsupp.linearEquivFunOnFinite k k (Fin r → Fin N))
  let c : Module.End k ((Fin r → Fin N) → k) ≃ₐ[k] Module.End k (MonoidAlgebra k (Fin r → Fin N)) :=
    e.symm.conjAlgEquiv k
  have hperm : ∀ σ, c (permOp k N r σ) = Representation.placePermutationFun k r (Fin N) σ := by
    intro σ
    refine LinearMap.ext fun x => MonoidAlgebra.coeff_injective (Finsupp.ext fun i => ?_)
    simp [c, e, permOp, Representation.placePermutationFun, Representation.coeff_ofMulAction,
      LinearEquiv.conjAlgEquiv_apply]
    rfl
  have hmem : ∀ s, s ∈ Subalgebra.centralizer k (Set.range (permOp k N r)) ↔
      c s ∈ schurAlgebra k N r := by
    intro s
    simp only [schurAlgebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
    refine forall_congr' fun σ => ?_
    rw [← hperm, ← map_mul, ← map_mul, c.injective.eq_iff]
  exact ⟨{ toFun := fun s => ⟨c s, (hmem s).1 s.2⟩
           invFun := fun t => ⟨c.symm t, (hmem _).2 (by simp [t.2])⟩
           left_inv := fun s => Subtype.ext (c.symm_apply_apply _)
           right_inv := fun t => Subtype.ext (c.apply_symm_apply _)
           map_mul' := fun s t => Subtype.ext (map_mul c _ _)
           map_add' := fun s t => Subtype.ext (map_add c _ _)
           commutes' := fun a => Subtype.ext (c.commutes a) }, fun s => rfl⟩

/-- The Young diagram whose row `a < N` has length `w a`, for non-increasing `w : Fin N → ℤ`. -/
def diagramOfWeight {N : ℕ} (w : Fin N → ℤ) (hw : Antitone w) : YoungDiagram where
  cells := Finset.univ.biUnion fun a : Fin N =>
    (Finset.range (w a).toNat).image fun j => ((a : ℕ), j)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ h
    simp only [Finset.coe_biUnion, Finset.coe_image, Finset.coe_range, Finset.coe_univ,
      Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_image, Set.mem_Iio,
      Prod.mk.injEq] at h ⊢
    obtain ⟨a, b, hb, rfl, rfl⟩ := h
    have hi' : i' < N := lt_of_le_of_lt hi a.2
    refine ⟨⟨i', hi'⟩, j', ?_, rfl, rfl⟩
    have := hw (show (⟨i', hi'⟩ : Fin N) ≤ a from hi)
    have : (w a).toNat ≤ (w ⟨i', hi'⟩).toNat := Int.toNat_le_toNat this
    omega

theorem mem_diagramOfWeight {N : ℕ} {w : Fin N → ℤ} {hw : Antitone w} {i j : ℕ} :
    (i, j) ∈ diagramOfWeight w hw ↔ ∃ h : i < N, j < (w ⟨i, h⟩).toNat := by
  rw [← YoungDiagram.mem_cells]
  simp only [diagramOfWeight, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hb, rfl, rfl⟩; exact ⟨a.2, hb⟩
  · rintro ⟨h, hj⟩; exact ⟨⟨i, h⟩, j, hj, rfl, rfl⟩

theorem rowLen_diagramOfWeight {N : ℕ} {w : Fin N → ℤ} {hw : Antitone w} (a : Fin N) :
    (diagramOfWeight w hw).rowLen a = (w a).toNat := by
  refine le_antisymm (le_of_forall_lt fun c hc => ?_) (le_of_forall_lt fun c hc => ?_)
  · obtain ⟨_, h⟩ := mem_diagramOfWeight.1 (YoungDiagram.mem_iff_lt_rowLen.2 hc); exact h
  · exact YoungDiagram.mem_iff_lt_rowLen.1 (mem_diagramOfWeight.2 ⟨a.2, hc⟩)

/-- For a diagram with rows `< N`: `λ₀ + ⋯ + λ_{k-1} = Σ_{a < k} λ_a`. -/
theorem rowLenSum_eq_sum {N : ℕ} (μ : YoungDiagram) (hμ : ∀ c ∈ μ.cells, c.1 < N) (k : ℕ) :
    (μ.rowLenSum k : ℤ) = ∑ a : Fin N, if (a : ℕ) < k then (μ.rowLen a : ℤ) else 0 := by
  rw [YoungDiagram.rowLenSum, Finset.card_eq_sum_card_fiberwise (f := fun c => c.1)
    (t := Finset.range N) fun c hc => Finset.mem_range.2 (hμ c (Finset.mem_filter.1 hc).1),
    Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => ((Finset.filter (fun c => c.1 = i)
      (Finset.filter (fun c => c.1 < k) μ.cells)).card : ℤ))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter, YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  split_ifs with ha
  · congr 2
    ext c
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, _, h⟩ => ⟨hc, h⟩, fun ⟨hc, h⟩ => ⟨hc, by omega, h⟩⟩
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro c - ⟨h, h'⟩; exact ha (by omega)

/-- `Λ⁺(N,r)` as integer weights is Canon's `BoundedPartition N r`: rows of lengths `w₀, w₁, …`,
and `Dominates` is the dominance order `≤` of `BoundedPartition`. -/
theorem exists_equiv_boundedPartition (N r : ℕ) :
    ∃ e : dominantWeights N r ≃ BoundedPartition N r,
      (∀ (w : dominantWeights N r) (a : Fin N), ((e w).diagram.rowLen a : ℤ) = w.1 a) ∧
        ∀ v w : dominantWeights N r, Dominates w.1 v.1 ↔ e v ≤ e w := by
  have hrow : ∀ (w : dominantWeights N r) (a : Fin N),
      ((diagramOfWeight w.1 w.2.1).rowLen a : ℤ) = w.1 a := fun w a => by
    rw [rowLen_diagramOfWeight, Int.toNat_of_nonneg (w.2.2.1 a)]
  have hfst : ∀ w : dominantWeights N r, ∀ c ∈ (diagramOfWeight w.1 w.2.1).cells, c.1 < N :=
    fun w ⟨i, j⟩ hc => (mem_diagramOfWeight.1 hc).1
  have hsum : ∀ μ : YoungDiagram, (∀ c ∈ μ.cells, c.1 < N) →
      (μ.cells.card : ℤ) = ∑ a : Fin N, (μ.rowLen a : ℤ) := fun μ hμ => by
    have := rowLenSum_eq_sum μ hμ N
    simp only [Fin.is_lt, if_true] at this
    rw [← this, YoungDiagram.rowLenSum, Finset.filter_true_of_mem hμ]
  let e : dominantWeights N r ≃ BoundedPartition N r :=
    { toFun := fun w => ⟨diagramOfWeight w.1 w.2.1, by
          have := hsum _ (hfst w)
          simp only [hrow, w.2.2.2] at this
          exact_mod_cast this, hfst w⟩
      invFun := fun μ => ⟨fun a => μ.diagram.rowLen a,
          fun a b hab => Nat.cast_le.2 (μ.diagram.rowLen_anti a b hab),
          fun a => Int.natCast_nonneg _, by rw [← hsum _ μ.fst_lt, μ.card_cells]⟩
      left_inv := fun w => Subtype.ext (funext fun a => hrow w a)
      right_inv := fun μ => by
        obtain ⟨μ, h₁, h₂⟩ := μ
        simp only [BoundedPartition.mk.injEq]
        refine SetLike.ext fun ⟨i, j⟩ => ?_
        rw [mem_diagramOfWeight, YoungDiagram.mem_iff_lt_rowLen]
        simp only [Int.toNat_natCast]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨h₂ _ (YoungDiagram.mem_iff_lt_rowLen.2 h), h⟩ }
  refine ⟨e, hrow, fun v w => ?_⟩
  show _ ↔ ∀ k, (diagramOfWeight v.1 v.2.1).rowLenSum k ≤ (diagramOfWeight w.1 w.2.1).rowLenSum k
  simp only [← Nat.cast_le (α := ℤ), rowLenSum_eq_sum _ (hfst _), hrow]
  exact ⟨fun h k => h.1 k, fun h => ⟨h, by rw [v.2.2.2, w.2.2.2]⟩⟩

/-- `f(M)` is the truncation `ξM` with `S(N,r)` acting through `cornerEmbedding`. -/
theorem quotientFunctor_obj {k : Type} [CommRing k] {N N' r : ℕ} (h : N ≤ N')
    (M : ModuleCat.{0} (SchurAlgebra k N' r)) :
    (quotientFunctor k r h).obj M = ModuleCat.of _ (truncation k r h M) := rfl

/-- `ξ_{(1,0)} ∈ S(2,1)` fixes `e_(0)` (content `(1,0)`) and kills `e_(1)` (content `(0,1)`). -/
theorem weightIdempotent_apply :
    (weightIdempotent ℚ 2 1 ![1, 0] : Module.End ℚ ((Fin 1 → Fin 2) → ℚ))
        (fun _ => 1) ![0] = 1 ∧
      (weightIdempotent ℚ 2 1 ![1, 0] : Module.End ℚ ((Fin 1 → Fin 2) → ℚ))
        (fun _ => 1) ![1] = 0 := by
  constructor
  · show (if content ![(0 : Fin 2)] = ![1, 0] then (1 : ℚ) else 0) = 1
    rw [if_pos (by decide)]
  · show (if content ![(1 : Fin 2)] = ![1, 0] then (1 : ℚ) else 0) = 0
    rw [if_neg (by decide)]

/-- Over the field `ℚ` any two non-zero modules are in one block. -/
theorem sameBlock_rat : Module.SameBlock ℚ ℚ (ℚ × ℚ) := by
  intro z _ hz
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hz with rfl | rfl
  · exact ⟨fun h' => absurd (show (0 : ℚ) = 1 by simpa using h' 1) zero_ne_one,
      fun h' => absurd (show (0 : ℚ × ℚ) = 1 by simpa using h' 1) zero_ne_one⟩
  · simp

/-- `ℚ` and the zero module are not in one block (`z = 0` acts as the identity only on `0`). -/
theorem not_sameBlock_rat_zero : ¬ Module.SameBlock ℚ ℚ (Fin 0 → ℚ) := by
  intro h
  have := (h 0 (fun y => by simp) IsIdempotentElem.zero).2 (fun _ => Subsingleton.elim _ _) 1
  simp at this

/-- `serreClosure` is closed under extensions: `ℚ ⊕ ℚ` is in the Serre subcategory of
`ModuleCat ℚ` generated by `ℚ`. -/
theorem serreClosure_rat_biprod :
    ObjectProperty.serreClosure (fun X : ModuleCat.{0} ℚ => Nonempty (X ≅ ModuleCat.of ℚ ℚ))
      (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ) := by
  intro Q hQ hPQ
  have h₁ : Q (ModuleCat.of ℚ ℚ) := hPQ _ ⟨Iso.refl _⟩
  exact Q.prop_biprod h₁ h₁

/-- The Serre subcategory generated by the zero objects is the zero objects. -/
theorem serreClosure_isZero {C : Type*} [Category C] [Abelian C] (X : C) :
    ObjectProperty.serreClosure (IsZero (C := C)) X ↔ IsZero X :=
  ⟨fun h => h _ inferInstance le_rfl, fun hX _ _ hPQ => hPQ _ hX⟩

/-- `serreClosure P` is a Serre class. -/
theorem serreClosure_isSerreClass {C : Type*} [Category C] [Abelian C] (P : ObjectProperty C) :
    (ObjectProperty.serreClosure P).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, fun Q _ _ => Q.prop_of_isZero (isZero_zero C)⟩
  prop_of_mono f _ hY Q hQ hPQ := Q.prop_of_mono f (hY Q hQ hPQ)
  prop_of_epi f _ hX Q hQ hPQ := Q.prop_of_epi f (hX Q hQ hPQ)
  prop_X₂_of_shortExact hS h₁ h₃ Q hQ hPQ :=
    Q.prop_X₂_of_shortExact hS (h₁ Q hQ hPQ) (h₃ Q hQ hPQ)

/-- For a Serre class, `isoModulo` is Mathlib's `isoModSerre`. -/
theorem isoModulo_eq_isoModSerre {C : Type*} [Category C] [Abelian C] (P : ObjectProperty C)
    [P.IsSerreClass] : ObjectProperty.isoModulo P = ObjectProperty.isoModSerre P := rfl

/-- Williamson's `𝒩` is a Serre subcategory of `A`. -/
theorem steinbergSerreN_le_A (k : Type) [CommRing k] (p N : ℕ) :
    steinbergSerreN k p N ≤ steinbergSerreA k p N :=
  fun _ hX => hX _ (serreClosure_isSerreClass _) (fun _ hM => hM.1)

/-- `SameBlock` agrees with the block-idempotent formulation on simple modules when `M` lies in a
block (over a finite-dimensional algebra `1` is a sum of block idempotents, so every simple does):
`M, M'` are in one block iff one `IsBlockIdempotent` acts as the identity on both. -/
theorem sameBlock_iff_isBlockIdempotent {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [IsSimpleModule R M] [IsSimpleModule R M']
    (hM : ∃ e : R, IsBlockIdempotent e ∧ ∀ m : M, e • m = m) :
    Module.SameBlock R M M' ↔
      ∃ e : R, IsBlockIdempotent e ∧ (∀ m : M, e • m = m) ∧ ∀ m : M', e • m = m := by
  constructor
  · rintro h
    obtain ⟨e, he, heM⟩ := hM
    refine ⟨e, he, heM, (h e (fun y => ?_) he.isIdempotentElem).1 heM⟩
    exact (Semigroup.mem_center_iff.1 (Set.mem_center_iff.2 he.isMulCentral) y)
  · rintro ⟨e, he, heM, heM'⟩ z hz hzi
    have hze : IsMulCentral (z * e) := Set.mem_center_iff.1 <| Semigroup.mem_center_iff.2
      fun y => by
        rw [← mul_assoc, hz y, mul_assoc,
          Semigroup.mem_center_iff.1 (Set.mem_center_iff.2 he.isMulCentral) y, mul_assoc]
    have hzei : IsIdempotentElem (z * e) :=
      calc z * e * (z * e) = z * (e * z) * e := by simp only [mul_assoc]
        _ = z * (z * e) * e := by rw [hz e]
        _ = z * z * (e * e) := by simp only [mul_assoc]
        _ = z * e := by rw [hzi.eq, he.isIdempotentElem.eq]
    have hact : ∀ m : M, z • m = (z * e) • m := fun m => by rw [mul_smul, heM]
    have hact' : ∀ m : M', z • m = (z * e) • m := fun m => by rw [mul_smul, heM']
    have := IsSimpleModule.nontrivial R M
    have := IsSimpleModule.nontrivial R M'
    rcases he.eq_zero_or_eq (z * e) hzei hze (by rw [mul_assoc, he.isIdempotentElem.eq]) with
      h0 | h1
    · have hM0 : ¬ ∀ m : M, z • m = m := fun hm => by
        obtain ⟨m, hm0⟩ := exists_ne (0 : M)
        exact hm0 (by rw [← hm m, hact, h0, zero_smul])
      have hM0' : ¬ ∀ m : M', z • m = m := fun hm => by
        obtain ⟨m, hm0⟩ := exists_ne (0 : M')
        exact hm0 (by rw [← hm m, hact', h0, zero_smul])
      exact iff_of_false hM0 hM0'
    · exact iff_of_true (fun m => by rw [hact, h1, heM])
        (fun m => by rw [hact', h1, heM'])

/-- The quotient functor `A → A/𝒩` sends an `A`-morphism with kernel and cokernel in `𝒩` to an
isomorphism. -/
theorem isIso_serreSubquotientFunctor_map {C : Type*} [Category C] [Abelian C]
    (A 𝒩 : ObjectProperty C) {X Y : A.FullSubcategory} (f : X ⟶ Y)
    (hf : ObjectProperty.isoModulo 𝒩 f.hom) :
    IsIso ((ObjectProperty.serreSubquotientFunctor A 𝒩).map f) := by
  have : IsIso ((ObjectProperty.ι _).map ((ObjectProperty.serreSubquotientFunctor A 𝒩).map f)) :=
    MorphismProperty.Q_inverts _ _ hf
  exact isIso_of_fully_faithful (ObjectProperty.ι _) _

/-- Over `S(1, r)` the weight idempotent `ξ_w` is `1` at `w = (r)` and `0` otherwise: `I(1,r)` is a
point of content `(r)`. -/
theorem weightIdempotent_one (k : Type) [CommRing k] (r : ℕ) (w : Fin 1 → ℤ) :
    weightIdempotent k 1 r w = if w = fun _ => (r : ℤ) then 1 else 0 := by
  have hc : ∀ i : Fin r → Fin 1, content i = fun _ => (r : ℤ) := fun i =>
    funext fun a => by simp [content, Subsingleton.elim (i _) a]
  refine Subtype.ext <| LinearMap.ext fun f => funext fun i => ?_
  split_ifs with hw
  · simp [weightIdempotent, hc, hw]
  · simp only [weightIdempotent, hc]
    have : (fun _ : Fin 1 => (r : ℤ)) ≠ w := Ne.symm hw
    simp [this]

/-- Every simple `S(1, r)`-module has highest weight `(r)`. -/
theorem isSimpleOfHighestWeight_one (k : Type) [CommRing k] (r : ℕ) (M : Type)
    [AddCommGroup M] [Module (SchurAlgebra k 1 r) M] [IsSimpleModule (SchurAlgebra k 1 r) M] :
    IsSimpleOfHighestWeight k (N := 1) (r := r) M (fun _ => (r : ℤ)) := by
  have := IsSimpleModule.nontrivial (SchurAlgebra k 1 r) M
  refine ⟨inferInstance, ?_, fun v m hm => ?_⟩
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact ⟨m, by rwa [weightIdempotent_one, if_pos rfl, one_smul]⟩
  · rw [weightIdempotent_one] at hm
    split_ifs at hm with hv
    · subst hv; exact ⟨fun _ => le_rfl, rfl⟩
    · exact absurd (zero_smul _ m) hm

/-- Witness: `ℚ = k^{I(1,0)}` is a simple `S_ℚ(1, 0)`-module of highest weight `(0)`. -/
theorem isSimpleOfHighestWeight_rat :
    IsSimpleOfHighestWeight ℚ (N := 1) (r := 0) ((Fin 0 → Fin 1) → ℚ) (fun _ => 0) := by
  have : IsSimpleModule (SchurAlgebra ℚ 1 0) ((Fin 0 → Fin 1) → ℚ) := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun x hx z => ?_⟩
    have hx0 : x default ≠ 0 := fun h =>
      hx (funext fun i => by rw [Subsingleton.elim i default, h]; rfl)
    refine ⟨algebraMap ℚ (SchurAlgebra ℚ 1 0) (z default / x default), funext fun i => ?_⟩
    rw [Subsingleton.elim i default]
    show (z default / x default) * x default = z default
    field_simp
  exact_mod_cast isSimpleOfHighestWeight_one ℚ 0 ((Fin 0 → Fin 1) → ℚ)

/-- `st + ρ = (0) = (p·C(1,2))` at `N = 1`. -/
theorem steinbergWeight_add_rho_one (p : ℕ) :
    steinbergWeight p 1 + rho 1 = fun _ => ((p * Nat.choose 1 2 : ℕ) : ℤ) := by
  funext i; fin_cases i; simp [steinbergWeight, rho]

/-- Degenerate case `N = 1` (`r = p·C(1,2) = 0`, `st + ρ = st + xρ = 0`): a simple module lies in
`A` and not in `𝒩`. -/
theorem steinbergSerre_one (k : Type) [CommRing k] (p : ℕ)
    (M : ModuleCat.{0} (SchurAlgebra k 1 (p * Nat.choose 1 2)))
    [IsSimpleModule (SchurAlgebra k 1 (p * Nat.choose 1 2)) M] :
    steinbergSerreA k p 1 M ∧ ¬ steinbergSerreN k p 1 M := by
  have hM := isSimpleOfHighestWeight_one k (p * Nat.choose 1 2) M
  rw [← steinbergWeight_add_rho_one] at hM
  refine ⟨fun Q _ hPQ => hPQ _ ⟨_, hM, ⟨fun _ => le_rfl, rfl⟩, M, hM, fun _ _ _ => Iff.rfl⟩,
    fun hN => ?_⟩
  have := IsSimpleModule.nontrivial (SchurAlgebra k 1 (p * Nat.choose 1 2)) M
  refine not_subsingleton M (ModuleCat.isZero_iff_subsingleton.1
    (hN _ inferInstance fun X ⟨_, w, hw, hne⟩ => ?_))
  exfalso
  obtain ⟨m, hm⟩ := hw.2.1
  rw [weightIdempotent_one] at hm
  split_ifs at hm with hw'
  · exact hne 1 (by rw [hw', ← steinbergWeight_add_rho_one]; funext i; simp [permuteWeight])
  · exact hm (zero_smul _ m)

/-- `A` is not every module: `(k^{I(1,r)})^{(ℕ)}` is not Noetherian over `S_ℚ(1, r)`, while the
Noetherian modules form a Serre class containing the simple generators. -/
theorem not_steinbergSerreA_finsupp (p : ℕ) :
    ¬ steinbergSerreA ℚ p 1
      (ModuleCat.of (SchurAlgebra ℚ 1 (p * Nat.choose 1 2))
        (ℕ →₀ ((Fin (p * Nat.choose 1 2) → Fin 1) → ℚ))) := by
  set S := SchurAlgebra ℚ 1 (p * Nat.choose 1 2)
  set V := (Fin (p * Nat.choose 1 2) → Fin 1) → ℚ
  let Q : ObjectProperty (ModuleCat.{0} S) := fun X => IsNoetherian S X
  have hQ : Q.IsSerreClass :=
    { exists_zero := ⟨ModuleCat.of S PUnit, ModuleCat.isZero_of_subsingleton _,
        show IsNoetherian S PUnit from inferInstance⟩
      prop_of_mono := fun f _ hY => by
        have : IsNoetherian S _ := hY
        exact isNoetherian_of_injective f.hom ((ModuleCat.mono_iff_injective f).1 inferInstance)
      prop_of_epi := fun f _ hX => by
        have : IsNoetherian S _ := hX
        exact isNoetherian_of_surjective f.hom
          (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective f).1 inferInstance))
      prop_X₂_of_shortExact := fun {T} hT h₁ h₃ => by
        have : IsNoetherian S T.X₁ := h₁
        have : IsNoetherian S T.X₃ := h₃
        exact isNoetherian_of_range_eq_ker T.f.hom T.g.hom hT.exact.moduleCat_range_eq_ker }
  intro h
  have hX : IsNoetherian S (ℕ →₀ V) :=
    h Q hQ fun X ⟨_, hw, _⟩ => by
      have := hw.1
      show IsNoetherian S X
      infer_instance
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite S (ℕ →₀ V)).fg_top
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  have hle : Submodule.span S (s : Set (ℕ →₀ V)) ≤
      Finsupp.supported V S (↑(s.biUnion Finsupp.support) : Set ℕ) :=
    Submodule.span_le.2 fun x hx => (Finsupp.mem_supported _ _).2 fun i hi =>
      Finset.mem_biUnion.2 ⟨x, hx, hi⟩
  have hmem := hle (hs ▸ Submodule.mem_top (x := Finsupp.single n (1 : V)))
  rw [Finsupp.mem_supported] at hmem
  exact hn (hmem (by simp))

/-- A (strong) monoidal functor satisfies the tensor product theorem on every class. -/
theorem satisfiesTensorProductTheorem_of_monoidal {S K : Type*} [Category S] [MonoidalCategory S]
    [Category K] [MonoidalCategory K] (F : S ⥤ K) [F.Monoidal] (P : ObjectProperty S) :
    F.SatisfiesTensorProductTheorem P :=
  fun _ _ _ _ => inferInstance

/-- Every lax monoidal functor satisfies it on the empty class. -/
theorem satisfiesTensorProductTheorem_empty {S K : Type*} [Category S] [MonoidalCategory S]
    [Category K] [MonoidalCategory K] (F : S ⥤ K) [F.LaxMonoidal] :
    F.SatisfiesTensorProductTheorem (fun _ => False) :=
  fun _ _ h _ => h.elim

/-- `Option` (lax monoidal on `(Type, ×)`) does not: `Option 1 × Option 1 → Option (1 × 1)` is
not injective. -/
theorem option_not_satisfiesTensorProductTheorem :
    ¬ (ofTypeFunctor Option).SatisfiesTensorProductTheorem (fun _ : Type => True) := by
  intro h
  have hb := (isIso_iff_bijective _).1 (h PUnit PUnit trivial trivial)
  have h2 : ((none, some PUnit.unit) : Option PUnit.{1} × Option PUnit.{1}) = (none, none) :=
    hb.1 (a₁ := ((none, some PUnit.unit) : Option PUnit.{1} × Option PUnit.{1}))
      (a₂ := ((none, none) : Option PUnit.{1} × Option PUnit.{1})) rfl
  cases h2

/-- `X` placed in degree `1` (a `Gm`-weight-`1` representation). -/
noncomputable def concentratedInOne {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] (X : 𝒜) :
    GradedObject.RepPlus 𝒜 :=
  ⟨fun d => if d = 1 then X else 0, 1, fun d hd => by
    show IsZero (if d = 1 then X else 0)
    rw [if_neg (by omega)]
    exact isZero_zero _⟩

/-- A graded object concentrated in degree `-1` is bounded below: the bound may be negative. -/
theorem isBoundedBelow_concentratedInNegOne {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] (X : 𝒜) :
    GradedObject.IsBoundedBelow 𝒜 (fun d => if d = -1 then X else 0) :=
  ⟨-1, fun d hd => by
    show IsZero (if d = -1 then X else 0)
    rw [if_neg (by omega)]
    exact isZero_zero _⟩

/-- Exclusion: `ℚ` in every degree is not bounded below. -/
theorem not_isBoundedBelow_const_rat :
    ¬ GradedObject.IsBoundedBelow (ModuleCat.{0} ℚ) (fun _ => ModuleCat.of ℚ ℚ) := by
  rintro ⟨d₀, h⟩
  have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 (h (d₀ - 1) (by omega))
  exact absurd (Subsingleton.elim (0 : ℚ) 1) zero_ne_one

/-- At `N = 1` the image in `O` of a simple module satisfies `L(1)`. -/
theorem isSteinbergSimple_one (k : Type) [CommRing k] (p : ℕ)
    (M : ModuleCat.{0} (SchurAlgebra k 1 (p * Nat.choose 1 2)))
    [IsSimpleModule (SchurAlgebra k 1 (p * Nat.choose 1 2)) M] :
    IsSteinbergSimple k p 1 1
      ((ObjectProperty.serreSubquotientFunctor _ _).obj ⟨M, (steinbergSerre_one k p M).1⟩) := by
  refine ⟨⟨M, (steinbergSerre_one k p M).1⟩, ?_, ⟨Iso.refl _⟩⟩
  have h : steinbergWeight p 1 + permuteWeight 1 (rho 1) =
      fun _ => ((p * Nat.choose 1 2 : ℕ) : ℤ) := by
    rw [← steinbergWeight_add_rho_one]; funext i; simp [permuteWeight]
  rw [h]
  exact isSimpleOfHighestWeight_one k (p * Nat.choose 1 2) M

/-- `L(x)` is closed under isomorphism in `O`. -/
theorem isSteinbergSimple_isClosedUnderIsomorphisms (k : Type) [CommRing k] (p N : ℕ)
    (x : Equiv.Perm (Fin N)) : (IsSteinbergSimple k p N x).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨M, hM, ⟨f⟩⟩ => ⟨M, hM, ⟨f ≪≫ e⟩⟩

end SchurAlgebra.Sanity
