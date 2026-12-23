import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.QuantumGroup.KirillovReshetikhin.Statements
import Canon.QuantumGroup.QuantumAffineQCharacter.Proofs.Injective

/-!
# The T-system

The classes and q-characters of Kirillov–Reshetikhin modules satisfy the T-system.
-/

namespace QuantumGroup

open QuantumGroup.QuantumAffine in
/-- The T-system.

Route: as in Hernandez. The modules exist by the theorem of Chari and Pressley
(`QuantumGroup.QuantumAffine.exists_simple_typeOne_of_points`). A Kirillov–Reshetikhin module is
special: its q-character is its highest monomial plus monomials below it by the last factor `A`
(`QuantumGroup.QuantumAffine.qCharacter_kirillovReshetikhin`). Of the cited lemmas on the subspaces
spanned by the lowering modes, the first is `QuantumAffine.LoopAction.mapsTo_lowered` and the second
`QuantumAffine.LoopAction.lowered_le_iSup_lSpace`, for all nodes at once. Departure: the first
monomial below the highest one is computed from the relations
(`QuantumAffine.LoopAction.string_special`), so the cited q-characters for `sl₂`, cyclic tensor
products of fundamental modules and restrictions to the subalgebra of a node are not used here. The
cited theorem on the image of the q-character, of Frenkel, Reshetikhin and Mukhin, is used in two
parts: the screening operators kill q-characters
(`QuantumGroup.QuantumAffine.screeningOperator_qCharacter`), by the cited decomposition of a module
at a node (`QuantumAffine.LoopAction.exists_node_decomposition`), and what they kill is zero if all
its monomials have negative exponents (`QuantumGroup.QuantumAffine.eq_zero_of_forall_exists_neg`).
So dominant monomials decide. Those of the two products are found in
`QuantumGroup.QuantumAffine.IsStringCharacter.sub_chainSum_mem`, the others being right-negative
(`QuantumGroup.QuantumAffine.isStrictlyRightNegative_sub_add`); departure: by the screening
operators, in place of the algorithm of Frenkel and Mukhin. With that of the last product, which is
special, they give the identity of q-characters,
`QuantumGroup.QuantumAffine.IsStringCharacter.tSystem`. For the identity of classes, tensor products
exist on the new realisation (`QuantumGroup.QuantumAffine.exists_isTensorProduct`), their
q-characters are the products (`QuantumGroup.QuantumAffine.qCharacter_of_isTensorProduct`), and the
q-character is injective (`QuantumGroup.QuantumAffine.qCharacter_injective_proved`). -/
theorem kirillovReshetikhin_tSystem_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (q : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (∀ (i : I) (k : ℕ) (a : ℂˣ),
      ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i k a) ∧
    ∀ W : I → ℕ → ℂˣ → TypeOneModule C q,
      (∀ i k a, IsKirillovReshetikhin C q (W i k a) i k a) →
    ∀ (i : I) (k : ℕ) (a : ℂˣ), 1 ≤ k →
      (∃ T U S : TypeOneModule C q,
        IsTensorProduct C q (W i k a) (W i k (a * q ^ (2 * C.d i))) T ∧
        IsTensorProduct C q (W i (k + 1) a) (W i (k - 1) (a * q ^ (2 * C.d i))) U ∧
        tSystemFactors C q i k a S) ∧
      (∀ T U S : TypeOneModule C q,
        IsTensorProduct C q (W i k a) (W i k (a * q ^ (2 * C.d i))) T →
        IsTensorProduct C q (W i (k + 1) a) (W i (k - 1) (a * q ^ (2 * C.d i))) U →
        tSystemFactors C q i k a S →
        RepGroup.of C q T = RepGroup.of C q U + RepGroup.of C q S) ∧
      ∀ S : TypeOneModule C q, tSystemFactors C q i k a S →
        qCharacter C q (W i k a) * qCharacter C q (W i k (a * q ^ (2 * C.d i))) =
          qCharacter C q (W i (k + 1) a) * qCharacter C q (W i (k - 1) (a * q ^ (2 * C.d i))) +
            qCharacter C q S := by
  have hfin : C.IsFiniteType := hC.1
  have hind : C.IsIndecomposable := hC.2.1
  have hq' : ¬ IsOfFinOrder q := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    exact hq n hn.ne' h1
  have hex := exists_typeOneModule_isKirillovReshetikhin hfin hq
  refine ⟨hex, fun W hW i k a hk => ?_⟩
  have htensor := exists_isTensorProduct hfin hind hq'
  have hχ : ∀ S, tSystemFactors C q i k a S →
      qCharacter C q (W i k a) * qCharacter C q (W i k (a * q ^ (2 * C.d i))) =
        qCharacter C q (W i (k + 1) a) * qCharacter C q (W i (k - 1) (a * q ^ (2 * C.d i))) +
          qCharacter C q S := by
    classical
    rintro S ⟨L, M, hnd, hL, hM, hS⟩
    let W' : I → ℕ → ℂˣ → TypeOneModule C q := fun j m b =>
      if j ∈ L ∧ (m, b) ∈ tSystemParameters C q i j k a then M j m b else W j m b
    have hW' : ∀ j m b, IsKirillovReshetikhin C q (W' j m b) j m b := fun j m b => by
      have hcongr : ∀ V V' : TypeOneModule C q, V = V' → IsKirillovReshetikhin C q V' j m b →
          IsKirillovReshetikhin C q V j m b := by
        rintro V V' rfl hV
        exact hV
      by_cases h : j ∈ L ∧ (m, b) ∈ tSystemParameters C q i j k a
      · exact hcongr _ _ (if_pos h) (hM j h.1 (m, b) h.2)
      · exact hcongr _ _ (if_neg h) (hW j m b)
    have hWi : ∀ m b, W' i m b = W i m b := fun m b =>
      if_neg fun h => ((hL i).mp h.1).1 rfl
    have h := qCharacter_tSystem hfin hq' W' hW' i hk a hnd hL
    have hl : (L.flatMap fun j => (tSystemParameters C q i j k a).map fun p => W' j p.1 p.2) =
        L.flatMap fun j => (tSystemParameters C q i j k a).map fun p => M j p.1 p.2 :=
      List.flatMap_congr fun j hj => List.map_congr_left fun p hp => if_pos ⟨hj, hp⟩
    rw [hl, hWi, hWi, hWi, hWi,
      ← qCharacter_of_isTensorProductList hfin hind hq' _ S hS] at h
    exact h
  refine ⟨?_, fun T U S hT hU hS => ?_, hχ⟩
  · obtain ⟨T, hT⟩ := htensor (W i k a) (W i k (a * q ^ (2 * C.d i)))
    obtain ⟨U, hU⟩ := htensor (W i (k + 1) a) (W i (k - 1) (a * q ^ (2 * C.d i)))
    let L := ((Finset.univ : Finset I).filter fun j => j ≠ i ∧ C.cartan j i ≠ 0).toList
    obtain ⟨S, hS⟩ := exists_isTensorProductList htensor
      (L.flatMap fun j => (tSystemParameters C q i j k a).map fun p => W j p.1 p.2)
    exact ⟨T, U, S, hT, hU, L, W, Finset.nodup_toList _, by simp [L], fun j _ p _ => hW j p.1 p.2,
      hS⟩
  obtain ⟨φ, -, hφ, hinj⟩ := qCharacter_injective_proved C q hfin hind hq'
  refine hinj ?_
  rw [map_add, hφ, hφ, hφ, qCharacter_of_isTensorProduct hfin hind hq' _ _ T hT,
    qCharacter_of_isTensorProduct hfin hind hq' _ _ U hU]
  exact hχ S hS

end QuantumGroup
