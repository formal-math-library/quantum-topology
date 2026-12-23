import Canon.WFoam.Expansion.OperationSet
import Canon.WFoam.Expansion.Sanity
import Canon.Lemmas.StatementNotions.WFoam.WiringPowers

/-!
# Tests for homomorphic expansions with a set of operations

With all operations the notion gives back the homomorphic expansions of orientable w-tangled
foams. With the operations of Theorem 4.23's proof it is met, by an expansion that need not be
homomorphic for all of them, and it amounts to an expansion of `wTFo` commuting with them. A
structure without operations has no expansion at all, as its second power of the augmentation
ideal is zero and arrow diagrams with two arrows are not; the zero family is no expansion either.
-/

namespace WFoamB

namespace OperationSetSanity

open Diagram ExpansionSanity ArrowFoamSanity

/-- With all operations: the homomorphic expansions of `wTFo`. -/
theorem isHomomorphicExpansionWith_univ_iff (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    IsHomomorphicExpansionWith K Set.univ Z ↔ IsHomomorphicExpansionO K Z :=
  (isHomomorphicExpansionWith_iff_on (fun _ => Set.mem_univ _) Z).trans
    (isHomomorphicExpansionOn_univ_iff K Z)

/-- With the operations of the proof of Theorem 4.23: expansions of `wTFo` that commute with
these operations. -/
theorem isHomomorphicExpansionWith_capFree_iff (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Z ↔
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z :=
  isHomomorphicExpansionWith_iff_on wiring_mem_capFree Z

/-- A homomorphic expansion for these operations exists, and need not be one for all. -/
theorem exists_isHomomorphicExpansionWith (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Z ∧
        ¬IsHomomorphicExpansionWith K Set.univ Z := by
  obtain ⟨Z, h, hn⟩ := exists_isHomomorphicExpansionOn_not_isHomomorphicExpansionO K
  exact ⟨Z, (isHomomorphicExpansionWith_capFree_iff K Z).2 h,
    fun h' => hn ((isHomomorphicExpansionWith_univ_iff K Z).1 h')⟩

/-- The value on the crossing is the two strands plus, in degree one, the arrow from the over
strand to the under strand. -/
theorem crossing_sub_strands (K : Type*) [Field K] {P : Set oSkeletonSig.Op}
    (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionWith K P Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) :
    Z _ (wTFo.gen (Sum.inl true)).2 0 = Z _ t 0 ∧
      (Z _ (wTFo.gen (Sum.inl true)).2 1 - Z _ t 1).1 = ArrowSpace.of K true (crossing ()) :=
  IsHomomorphicExpansionOn.crossing_sub_strands K Z
    ((isHomomorphicExpansionWith_iff_on hP Z).1 hZ) t ht

/-- An expansion commutes with every operation of the structure. -/
theorem commutes (K : Type*) [Field K] {P : Set oSkeletonSig.Op}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionWith K P Z) (β : oSkeletonSig.Op) (hβ : β ∈ P)
    (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)) :
    Z (oSkeletonSig.cod β) (wTFo.op β a) = (Aswo K).op β (fun i => Z _ (a i)) :=
  hZ.2 ⟨β, hβ⟩ a

/-- Without operations the powers of the augmentation ideal stop after the first. -/
theorem eq_zero_of_augPow_empty (K : Type*) [Field K] {m : ℕ}
    {α : (oSkeletonSigWith ∅).Kind} {f : (wTFoWith ∅).Obj α →₀ K}
    (h : AlgStructure.AugPow (wTFoWith ∅) K m α f) (hm : 2 ≤ m) : f = 0 := by
  induction h with
  | zero => rfl
  | all => omega
  | aug => omega
  | op β => exact absurd β.2 (Set.notMem_empty _)
  | add m α f g _ _ hf hg => rw [hf hm, hg hm, add_zero]
  | smul m α c f _ hf => rw [hf hm, smul_zero]
  | anti m α f _ hf => exact hf (by omega)

set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- **The structure without operations has no expansion**: the notion is not vacuous there. -/
theorem not_isHomomorphicExpansionWith_empty (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    ¬IsHomomorphicExpansionWith K ∅ Z := by
  rintro ⟨⟨π, -, hA⟩, -⟩
  let α : oSkeletonSig.Kind := genKind true (Sum.inl true)
  let a : ArrowSpace K true α 2 :=
    ⟨ArrowSpace.of K true (parallelArrows 2), of_parallel_mem K true 2⟩
  have h0 : π 2 α a = (wTFoWith ∅).gradMk K 2 α 0 := by
    rw [map_zero]
    obtain ⟨⟨f, hf⟩, e⟩ := Submodule.Quotient.mk_surjective _ (π 2 α a)
    rw [← e]
    have : f = 0 := eq_zero_of_augPow_empty K hf le_rfl
    subst this
    rfl
  have h : (0 : ArrowSpace K true α 2) = a := by
    refine Eq.trans ?_ ((hA.2 2 α 0).2 a h0)
    exact (Finsupp.sum_zero_index).symm
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight h2 true (fun _ => ((1 : K), (1 : K)))
    (ArrowFlow.cls K (parallelArrows 0))
  have h1 := congrArg (fun x : ArrowSpace K true α 2 => φ x.1) h
  rw [show φ a.1 = _ from hφ _, if_pos (weight_parallelArrows K 2).1,
    (weight_parallelArrows K 2).2] at h1
  exact zero_ne_one ((map_zero φ).symm.trans h1)

/-- The notion depends on the set: there is a homomorphic expansion for the operations of the proof
of Theorem 4.23 and none without operations. -/
theorem exists_capFree_not_empty (K : Type*) [Field K] [CharZero K] :
    (∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Z) ∧
      ¬∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionWith K ∅ Z :=
  ⟨let ⟨Z, h, _⟩ := exists_isHomomorphicExpansionWith K; ⟨Z, h⟩,
    fun ⟨Z, h⟩ => not_isHomomorphicExpansionWith_empty K two_ne_zero Z h⟩

/-- The zero family is no homomorphic expansion. -/
theorem not_isHomomorphicExpansionWith_zero (K : Type*) [Field K] (P : Set oSkeletonSig.Op)
    (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P) :
    ¬IsHomomorphicExpansionWith K P (fun α _ => (0 : ∀ m, ArrowSpace K true α m)) :=
  fun h => not_isHomomorphicExpansionOn_zero K P hP ((isHomomorphicExpansionWith_iff_on hP _).1 h)

set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- **Proposition 2.7 for any set of operations**: the map `π` that a homomorphic expansion comes
with is bijective in every degree, is the only map with which the family is an expansion, its
composite with the family is an expansion of the structure with values in its own associated
graded structure, and it takes each operation of `P` on arrow diagrams to that operation on the
classes. So this composite is a homomorphic expansion. -/
theorem proposition_two_seven (K : Type*) [Field K] (P : Set oSkeletonSig.Op)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionWith K P Z) :
    ∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] (wTFoWith P).GradPiece K m α,
      (∀ m α, Function.Bijective (π m α)) ∧
        AlgStructure.IsExpansion (wTFoWith P) K (fun α x m => π m α (Z α x m)) ∧
        (∀ π' : ∀ m α, ArrowSpace K true α m →ₗ[K] (wTFoWith P).GradPiece K m α,
          AlgStructure.IsAExpansion (wTFoWith P) K π' Z → ∀ m α a, π' m α a = π m α a) ∧
        ∀ (β : (oSkeletonSigWith P).Op) (m : Fin ((oSkeletonSigWith P).dom β).length → ℕ)
          (a : ∀ i, ArrowSpace K true (((oSkeletonSigWith P).dom β).get i) (m i))
          (f : ∀ i, (wTFoWith P).augSubmodule K (m i) (((oSkeletonSigWith P).dom β).get i)),
          (∀ i, π _ _ (a i) = (wTFoWith P).gradMk K _ _ (f i)) →
            π _ _ ((AswoWith K P).op β (fun i => Pi.single (m i) (a i)) (∑ i, m i)) =
              (wTFoWith P).gradMk K _ _ ⟨(wTFoWith P).opLin K β (fun i => (f i).1),
                AlgStructure.AugPow.op β m _ (fun i => (f i).2)⟩ := by
  obtain ⟨⟨π, -, hA⟩, hhom⟩ := hZ
  exact ⟨π, AlgStructureSanity.pi_bijective _ K hA,
    AlgStructureSanity.isExpansion_of_isAExpansion _ K hA,
    fun π' h' m α a => AlgStructureSanity.pi_unique _ K h' hA m α a,
    fun β m a f hf => AlgStructureSanity.pi_op_of_isHom (wTFoWith P) K hA (AswoWith K P).op hhom
      (fun β => aswo_op_multilinear K β.1) (fun β => aswo_op_graded K β.1) β m a f hf⟩

end OperationSetSanity

end WFoamB
