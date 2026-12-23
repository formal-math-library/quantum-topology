/-
Tests for the pure sphere braid Lie algebra and its relations.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.Links2.SphereBraid.FiveStrings
import Canon.Published2.SphereBraid.Relations

/-!
# Tests for the pure sphere braid Lie algebra

* the generators satisfy the relations, and the homomorphisms to a Lie algebra are the families of
  elements that do;
* it is a quotient of the Drinfeld–Kohno Lie algebra with one string less;
* the four-term relation;
* three strings, for which the Lie algebra is trivial if `2` is invertible;
* for five strings, the projection to the free Lie algebra with two generators, and the presentation
  by the generators of neighbouring strings on a circle.
-/

namespace Published2.SphereBraid.RelationsSanity

variable {L : Type*} [LieRing L]

/-- Property. The generator of two strings commutes with the sum of those that join them to a third
one. -/
theorem four_term {n : ℕ} {X : Fin n → Fin n → L} (h : IsFamily X) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : ⁅X i j, X i k + X j k⁆ = 0 := by
  have h0 : ∑ l, X l k = 0 :=
    (Finset.sum_congr rfl fun l _ => h.symm l k).trans (h.sum_eq_zero k)
  have h1 := lie_sum Finset.univ (fun l => X l k) (X i j)
  rw [h0, lie_zero] at h1
  rw [lie_add, h1]
  symm
  exact Fintype.sum_eq_add i j hij fun l hl => h.lie_eq_zero _ _ _ _ hl.1.symm hik hl.2.symm hjk

/-- Value. For three strings all generators vanish, if no element has order two. -/
theorem isFamily_three_iff (hL : ∀ x : L, 2 • x = 0 → x = 0) (X : Fin 3 → Fin 3 → L) :
    IsFamily X ↔ ∀ i j, X i j = 0 := by
  constructor
  · intro h
    have s0 := h.sum_eq_zero 0
    have s1 := h.sum_eq_zero 1
    have s2 := h.sum_eq_zero 2
    simp only [Fin.sum_univ_three, h.self, h.symm 1 0, h.symm 2 0, h.symm 2 1, zero_add,
      add_zero] at s0 s1 s2
    have e : X 0 1 = 0 := hL _ (by
      have : 2 • X 0 1 = (X 0 1 + X 0 2) + (X 0 1 + X 1 2) - (X 0 2 + X 1 2) := by abel
      rw [this, s0, s1, s2, add_zero, sub_zero])
    rw [e, zero_add] at s0 s1
    intro i j
    fin_cases i <;> fin_cases j
    exacts [h.self 0, e, s0, (h.symm 1 0).trans e, h.self 1, s1, (h.symm 2 0).trans s0,
      (h.symm 2 1).trans s1, h.self 2]
  · intro h
    exact ⟨fun i => h i i, fun i j => (h i j).trans (h j i).symm,
      fun i => Finset.sum_eq_zero fun j _ => h i j, fun i j k l _ _ _ _ => by rw [h, zero_lie]⟩

/-- Example. For five strings there is a projection to the free Lie algebra with two generators: any
two elements are the generators of the first and the second, and of the second and the third string
in a family in which the generators of the last string vanish. -/
theorem exists_isFamily_of_pair (x y : L) :
    ∃ X : Fin 5 → Fin 5 → L, IsFamily X ∧ X 0 1 = x ∧ X 1 2 = y ∧ ∀ i, X i 4 = 0 := by
  refine ⟨ofCircle ![x, y, x, 0, 0], isFamily_ofCircle (fun i => ?_) ?_, rfl, rfl, fun i => ?_⟩
  · fin_cases i
    exacts [lie_self x, lie_zero y, lie_zero x, zero_lie x, zero_lie y]
  · rw [Fin.sum_univ_five]
    show ⁅x, y⁆ + ⁅y, x⁆ + ⁅x, (0 : L)⁆ + ⁅(0 : L), (0 : L)⁆ + ⁅(0 : L), x⁆ = 0
    rw [lie_zero, lie_zero, zero_lie, add_zero, add_zero, add_zero, ← lie_skew, neg_add_cancel]
  · fin_cases i
    exacts [rfl, by show x - 0 - x = 0; simp, by show x - x - 0 = 0; simp, rfl, rfl]

/-- Property. For five strings the generators `a i` of the strings `i` and `i + 1` on a circle
suffice, with the relations that `a i` and `a (i + 2)` commute and that the sum of all brackets
`[a i, a (i + 1)]` vanishes.  It is assumed that no element has order two. -/
theorem existsUnique_isFamily_iff (hL : ∀ x : L, 2 • x = 0 → x = 0) (a : Fin 5 → L) :
    (∃! X : Fin 5 → Fin 5 → L, IsFamily X ∧ ∀ i, X i (i + 1) = a i) ↔
      (∀ i, ⁅a i, a (i + 2)⁆ = 0) ∧ ∑ i, ⁅a i, a (i + 1)⁆ = 0 :=
  SphereBraid.existsUnique_isFamily_iff hL a

section LieAlgebra

variable (k : Type*) [CommRing k] {n : ℕ}

open LieSubmodule.Quotient in
/-- The generators of the pure sphere braid Lie algebra satisfy the relations. -/
theorem isFamily_gen : IsFamily (PureLieAlgebra.gen k (n := n)) := by
  have h {x : FreeLieAlgebra k (Fin n × Fin n)} (hx : ∀ I : LieIdeal k (FreeLieAlgebra k _),
      (IsFamily fun i j => (mk (FreeLieAlgebra.of k (i, j)) : _ ⧸ I)) → (mk x : _ ⧸ I) = 0) :
      (mk x : PureLieAlgebra k n) = 0 := by
    rw [mk_eq_zero', relationIdeal, sInf_eq_iInf', LieSubmodule.mem_iInf]
    exact fun I => mk_eq_zero'.1 (hx I I.2)
  have hsum (I : LieIdeal k (FreeLieAlgebra k (Fin n × Fin n))) (i : Fin n) :
      (mk (∑ j, FreeLieAlgebra.of k (i, j)) : _ ⧸ I) = ∑ j, mk (FreeLieAlgebra.of k (i, j)) :=
    map_sum I.toSubmodule.mkQ _ _
  refine ⟨fun i => h fun I hI => hI.self i, fun i j => sub_eq_zero.1 (h fun I hI =>
    sub_eq_zero.2 (hI.symm i j)), fun i => (hsum _ i).symm.trans (h fun I hI =>
      (hsum I i).trans (hI.sum_eq_zero i)), fun i j l m hil him hjl hjm => ?_⟩
  exact (mk_bracket _ _ _).symm.trans (h fun I hI =>
    (mk_bracket _ _ _).trans (hI.lie_eq_zero i j l m hil him hjl hjm))

variable {k} {L : Type*} [LieRing L] [LieAlgebra k L]

/-- The images of a family under a homomorphism of Lie algebras are a family. -/
theorem IsFamily.map {L' : Type*} [LieRing L'] [LieAlgebra k L'] {X : Fin n → Fin n → L}
    (h : IsFamily X) (f : L →ₗ⁅k⁆ L') : IsFamily fun i j => f (X i j) := by
  refine ⟨fun i => ?_, fun i j => congrArg f (h.symm i j), fun i => ?_,
    fun i j l m h1 h2 h3 h4 => ?_⟩
  · rw [h.self, map_zero]
  · rw [← map_sum, h.sum_eq_zero, map_zero]
  · rw [← LieHom.map_lie, h.lie_eq_zero i j l m h1 h2 h3 h4, map_zero]

/-- The universal property: the homomorphisms from the pure sphere braid Lie algebra to a Lie
algebra are the families of elements that satisfy the relations. -/
theorem isFamily_iff_existsUnique_lieHom (X : Fin n → Fin n → L) : IsFamily X ↔
    ∃! f : PureLieAlgebra k n →ₗ⁅k⁆ L, ∀ i j, f (PureLieAlgebra.gen k i j) = X i j := by
  constructor
  · intro h
    let F := FreeLieAlgebra.lift k fun p : Fin n × Fin n => X p.1 p.2
    have hF (i j : Fin n) : F (FreeLieAlgebra.of k (i, j)) = X i j :=
      FreeLieAlgebra.lift_of_apply _ _
    have hz {x : FreeLieAlgebra k (Fin n × Fin n)} (hx : F x = 0) :
        (LieSubmodule.Quotient.mk x : _ ⧸ F.ker) = 0 :=
      LieSubmodule.Quotient.mk_eq_zero'.2 (F.mem_ker.2 hx)
    have hker : relationIdeal k n ≤ F.ker := by
      refine sInf_le ⟨fun i => hz ((hF i i).trans (h.self i)), fun i j => sub_eq_zero.1 (hz ?_),
        fun i => (map_sum F.ker.toSubmodule.mkQ _ _).symm.trans (hz ?_), fun i j l m h1 h2 h3 h4 =>
          (LieSubmodule.Quotient.mk_bracket _ _ _).symm.trans (hz ?_)⟩
      · rw [map_sub, hF, hF, h.symm, sub_self]
      · rw [map_sum, ← h.sum_eq_zero i]
        exact Finset.sum_congr rfl fun j _ => hF i j
      · rw [LieHom.map_lie, hF, hF, h.lie_eq_zero i j l m h1 h2 h3 h4]
    refine ⟨{ toLinearMap := (relationIdeal k n).toSubmodule.liftQ F.toLinearMap hker,
              map_lie' := fun {a b} => ?_ }, hF, fun f hf => ?_⟩
    · induction a using Submodule.Quotient.induction_on with | _ u => ?_
      induction b using Submodule.Quotient.induction_on with | _ v => ?_
      exact F.map_lie u v
    · let π : FreeLieAlgebra k (Fin n × Fin n) →ₗ⁅k⁆ PureLieAlgebra k n :=
        { (relationIdeal k n).toSubmodule.mkQ with map_lie' := rfl }
      have hπ : f.comp π = F := FreeLieAlgebra.hom_ext fun p =>
        (hf p.1 p.2).trans (hF p.1 p.2).symm
      refine LieHom.ext fun a => ?_
      induction a using Submodule.Quotient.induction_on with | _ u => ?_
      exact DFunLike.congr_fun hπ u
  · rintro ⟨f, hf, -⟩
    obtain rfl : (fun i j => f (PureLieAlgebra.gen k i j)) = X := funext fun i => funext (hf i)
    exact IsFamily.map (isFamily_gen k) f

/-- The pure sphere braid Lie algebra is a quotient of the Drinfeld–Kohno Lie algebra with one
string less. -/
theorem exists_surjective_drinfeldKohno (k : Type*) [CommRing k] (n : ℕ) :
    ∃ π : ChordDiagram.DrinfeldKohnoLieAlgebra k n →ₗ⁅k⁆ PureLieAlgebra k (n + 1),
      Function.Surjective π ∧ ∀ (i j : Fin n) (h : i ≠ j),
        π (ChordDiagram.DrinfeldKohnoLieAlgebra.gen k i j h) =
          PureLieAlgebra.gen k i.castSucc j.castSucc := by
  have hX := isFamily_gen k (n := n + 1)
  obtain ⟨π, hπ⟩ := ChordDiagram.DrinfeldKohnoLieAlgebra.exists_lieHom k
    (fun i j : Fin n => PureLieAlgebra.gen k i.castSucc j.castSucc)
    (fun i j _ => hX.symm _ _) (fun i j l m _ _ h1 h2 h3 h4 => hX.lie_eq_zero _ _ _ _
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))
    fun i j l h1 h2 h3 => four_term hX (by simpa using h1) (by simpa using h2) (by simpa using h3)
  refine ⟨π, fun x => ?_, hπ⟩
  have h0 (i j : Fin n) : PureLieAlgebra.gen k i.castSucc j.castSucc ∈ π.range := by
    rcases eq_or_ne i j with rfl | h
    · exact (hX.self _).symm ▸ π.range.zero_mem
    · exact ⟨_, hπ i j h⟩
  have h1 (i : Fin n) : PureLieAlgebra.gen k i.castSucc (Fin.last n) ∈ π.range := by
    have h := hX.sum_eq_zero i.castSucc
    rw [Fin.sum_univ_castSucc] at h
    rw [eq_neg_of_add_eq_zero_right h]
    exact neg_mem (sum_mem fun j _ => h0 i j)
  have h2 (i j : Fin (n + 1)) : PureLieAlgebra.gen k i j ∈ π.range := by
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (hX.self _).symm ▸ π.range.zero_mem
      | cast j => exact hX.symm _ _ ▸ h1 j
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact h1 i
      | cast j => exact h0 i j
  induction x using Submodule.Quotient.induction_on with | _ u => ?_
  let ρ : FreeLieAlgebra k (Fin (n + 1) × Fin (n + 1)) →ₗ⁅k⁆ PureLieAlgebra k (n + 1) :=
    { (relationIdeal k (n + 1)).toSubmodule.mkQ with map_lie' := rfl }
  have h : u ∈ π.range.comap ρ := by
    rw [FreeLieAlgebra.eq_top_of_forall_of_mem (S := π.range.comap ρ) fun p => h2 p.1 p.2]
    exact LieSubalgebra.mem_top u
  exact h

/-- For three strings it is trivial, if `2` is invertible. -/
theorem subsingleton_three (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Subsingleton (PureLieAlgebra k 3) := by
  have hX := (isFamily_three_iff (fun x hx => ?_) _).1 (isFamily_gen k (n := 3))
  · obtain ⟨f, -, hf⟩ := (isFamily_iff_existsUnique_lieHom (k := k)
      (PureLieAlgebra.gen k (n := 3))).1 (isFamily_gen k)
    have h : (LieHom.id : PureLieAlgebra k 3 →ₗ⁅k⁆ _) = 0 :=
      (hf _ fun _ _ => rfl).trans (hf 0 fun i j => (hX i j).symm).symm
    exact subsingleton_of_forall_eq 0 fun x => DFunLike.congr_fun h x
  · rw [← one_smul k x, ← invOf_mul_self (2 : k), mul_smul, ofNat_smul_eq_nsmul, hx, smul_zero]

/-- For five strings it has the free Lie algebra with two generators as a quotient. -/
theorem exists_surjective_free (k : Type*) [CommRing k] :
    ∃ f : PureLieAlgebra k 5 →ₗ⁅k⁆ FreeLieAlgebra k (Fin 2), Function.Surjective f := by
  obtain ⟨X, hX, h0, h1, -⟩ :=
    exists_isFamily_of_pair (FreeLieAlgebra.of k (0 : Fin 2)) (FreeLieAlgebra.of k 1)
  obtain ⟨f, hf, -⟩ := (isFamily_iff_existsUnique_lieHom (k := k) X).1 hX
  refine ⟨f, fun x => ?_⟩
  have h : x ∈ f.range := by
    rw [FreeLieAlgebra.eq_top_of_forall_of_mem (S := f.range) fun i => ?_]
    · exact LieSubalgebra.mem_top x
    · match i with
      | 0 => exact ⟨_, (hf 0 1).trans h0⟩
      | 1 => exact ⟨_, (hf 1 2).trans h1⟩
  exact h

end LieAlgebra

end Published2.SphereBraid.RelationsSanity
