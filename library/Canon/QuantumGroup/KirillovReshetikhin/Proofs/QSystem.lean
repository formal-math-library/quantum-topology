import Canon.Lemmas.QuantumAffine.CharacterPushforward
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.QSystem
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Translation
import Canon.QuantumGroup.KirillovReshetikhin.Statements

/-!
# The Q-system

The characters of Kirillov–Reshetikhin modules satisfy the Q-system.
-/

namespace QuantumGroup

open _root_.QuantumAffine QuantumAffine

/-- The Q-system.

Route: Hernandez's, by his T-system (`QuantumGroup.QuantumAffine.IsStringCharacter.tSystem`) and the
lengths of its factors (`QuantumGroup.QuantumAffine.prod_tSystemParameters_lengths`).  The lemma of
his earlier paper, that lowering multiplies monomials by inverse root monomials, is
`QuantumAffine.LoopAction.lowered_le_iSup_lSpace`; with it Kirillov–Reshetikhin modules are special
(`QuantumGroup.QuantumAffine.qCharacter_kirillovReshetikhin`).  The theorem of Frenkel–Reshetikhin
and Frenkel–Mukhin on the screening operators is
`QuantumGroup.QuantumAffine.screeningOperator_qCharacter`, and that a nonzero element they kill has
a monomial without negative exponents `QuantumGroup.QuantumAffine.eq_zero_of_forall_exists_neg`.
Independence of the parameter is the invariance of the screening kernels under translation of the
points (`QuantumGroup.QuantumAffine.IsStringCharacter.translate_eq`), and the character is the
q-character with the points forgotten
(`QuantumGroup.QuantumAffine.character_eq_mapDomain_qCharacter`).
Departure: the decomposition of a module over the subalgebra of a node and the modules of `𝔰𝔩₂` are
not used; the sum of a chain (`QuantumGroup.QuantumAffine.screeningOperator_chainSum`) takes their
place. -/
theorem kirillovReshetikhin_qSystem_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ Q : I → ℕ → AddMonoidAlgebra ℤ (I → ℤ),
      (∀ (i : I) (m : ℕ) (a : ℂˣ), ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module (QuantumAffine C q) V) (_ : IsScalarTower ℂ (QuantumAffine C q) V),
        QuantumAffine.IsKirillovReshetikhin C q V i m a) ∧
      (∀ (i : I) (m : ℕ) (a : ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V]
        [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V],
        QuantumAffine.IsKirillovReshetikhin C q V i m a →
          QuantumAffine.character C q V = Q i m) ∧
      (∀ i, Q i 0 = 1) ∧
      ∀ (i : I) (m : ℕ), 1 ≤ m →
        Q i m ^ 2 = Q i (m + 1) * Q i (m - 1) +
          ∏ j ∈ Finset.univ.filter (fun j => C.cartan i j < 0),
            ∏ t ∈ Finset.range (-C.cartan i j).toNat,
              Q j ⌊((C.cartan j i * m - t : ℤ) : ℚ) / (C.cartan i j : ℚ)⌋.toNat := by
  classical
  have hfin : C.IsFiniteType := hC.1
  have hq' : ¬ IsOfFinOrder q := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hq n hn.ne' h1
  choose V hV1 hV2 hV3 hV4 hV using fun i m a => exists_isKirillovReshetikhin hfin hq i m a
  let χ : I → ℕ → ℂˣ → QCharacterRing I := fun i m a =>
    @qCharacter I C q (V i m a) (hV1 i m a) (hV2 i m a) (hV3 i m a) (hV4 i m a)
  have hχ : ∀ i m a, IsStringCharacter C q i m a (χ i m a) := fun i m a =>
    @isStringCharacter_qCharacter I _ _ C q hfin hq' i m a (V i m a) (hV1 i m a) (hV2 i m a)
      (hV3 i m a) (hV4 i m a) (hV i m a)
  let π : QCharacterRing I →+* AddMonoidAlgebra ℤ (I → ℤ) :=
    AddMonoidAlgebra.mapDomainRingHom ℤ monomialWeight
  have hπ : ∀ t P, π (translateRingHom t P) = π P := fun t P => by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | single u c =>
      simp only [π, translateRingHom, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      congr 1
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [map_add, hf, hg]
      | single x n => simp [monomialWeight_single]
  have hinv : ∀ i m a (P : QCharacterRing I), IsStringCharacter C q i m a P →
      π P = π (χ i m 1) := fun i m a P hP => by
    rw [(hχ i m 1).translate_eq hfin hq' (t := a) (χ' := P) (by rwa [one_mul]), hπ]
  refine ⟨fun i m => π (χ i m 1), fun i m a => exists_isKirillovReshetikhin hfin hq i m a,
    fun i m a W _ _ _ _ hW => ?_, fun i => by simp only [(hχ i 0 1).eq_one, map_one],
    fun i m hm => ?_⟩
  · have := hW.1
    exact (character_eq_mapDomain_qCharacter hfin hq' hW.2.1).trans
      (hinv i m a _ (isStringCharacter_qCharacter hfin hq' hW))
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  set L := (Finset.univ.filter fun j => j ≠ i ∧ C.cartan j i ≠ 0).toList with hLdef
  have hL : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0 := fun j => by
    simp [hLdef]
  have h := congrArg π (IsStringCharacter.tSystem hfin hq' hχ p 1 (Finset.nodup_toList _) hL)
  simp only [map_mul, map_add, hinv i _ _ _ (hχ i _ _)] at h
  rw [pow_two, h, Nat.add_sub_cancel, ← toFinset_eq_filter_cartan_neg hL]
  congr 1
  rw [List.prod_toFinset _ (Finset.nodup_toList _), map_list_prod, List.map_flatMap,
    List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [Function.comp_apply, ← prod_tSystemParameters_lengths q hfin ((hL j).mp hj).1 ((hL j).mp hj).2
    (p + 1) 1 fun n => π (χ j n 1), List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => hinv j x.1 x.2 _ (hχ j x.1 x.2))

end QuantumGroup
