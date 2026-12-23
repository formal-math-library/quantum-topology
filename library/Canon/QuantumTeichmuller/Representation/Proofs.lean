/-
Proofs of the theorems of Bonahon and Liu on the representations of the Chekhov–Fock algebra.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedRepresentation
import Canon.QuantumTeichmuller.Representation.Statements

/-!
# Proofs: representations of the Chekhov–Fock algebra at odd roots of unity

The dimension of the irreducible representations and their classification by the scalars of the
`N`-th powers of the generators, of the puncture elements and of the total element.
-/

open Surface Skein

universe u w

namespace QuantumTeichmuller

variable {Sbar : Type*} [TopologicalSpace Sbar] {F : Type*} [Fintype F] {g p n : ℕ}

open Classical in
omit [Fintype F] in
/-- The numbers of ends are the end counts that the lemmas on the centre use. -/
theorem endCount_cast_eq {ι E : Type*} {v : ι → Sbar}
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F E) (j : ι) (f : F) (k : Fin 3) :
    (T.endCount (v j) (T.side f k) : ℤ) =
      (if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k)) = v j then 1 else 0) +
        if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner (k + 1))) = v j
          then 1 else 0 := by
  rw [T.endCount_eq (v j) rfl, Nat.cast_add, Nat.cast_ite, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rfl

/-- **Dimension of the irreducible representations at odd roots of unity.**

Route: Bonahon–Liu, Theorem 20. The structure of the algebra (Theorem 12) and Lemmas 17–19 are
replaced by `Skein.QuantumTorus.finrank_sq_eq_index` (the square of the dimension is the index of
the central exponents); the kernel of the form modulo `N` (Lemma 9) is
`Surface.forall_dvd_edgeForm_iff_exists_vertex`, whose index is
`Surface.PuncturedIdealTriangulation.index_eq_pow`. -/
theorem finrank_eq_pow_of_isIrreducible_proved (hS : IsOfType Sbar g 0 0) (hp : 1 ≤ p)
    (hgp : 2 < 2 * g + p) (v : Fin p → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F (Fin n)) (q : ℂˣ) {N : ℕ}
    (hN : Odd N) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) N) :
    n = 6 * g + 3 * p - 6 ∧
      (∀ i j : Fin n, edgeForm T.side (Pi.single i 1) (Pi.single j 1) ∈ Set.Icc (-2 : ℤ) 2) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
        Representation.IsIrreducible
            (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
          Module.finrank ℂ V = N ^ (3 * g + p - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  refine ⟨?_, fun i j => by convert T.edgeForm_single_mem_Icc hS hv i j, fun V _ _ _ ρ hρ => ?_⟩
  · have h := T.card_edges_add_six hS hv
    rw [Nat.card_fin] at h
    omega
  · exact Skein.ChekhovFock.finrank_eq_of_punctures T hS hv
      (K := fun j => T.endCount (v j)) (endCount_cast_eq T)
      (IsPrimitiveRoot.coe_units_iff.1 (by simpa using hq)) hN hgp ρ hρ

/-- **Classification of the irreducible representations at odd roots of unity.**

Route: Bonahon–Liu, Theorem 21, from Theorem 20 and Proposition 15. The centre is given by
`Surface.PuncturedIdealTriangulation.mem_centralExponents_iff` (Proposition 15), from Lemma 9, which
is `Surface.PuncturedIdealTriangulation.forall_dvd_edgeForm_iff`, proved at the corners in place of
the branched covering of Proposition 5; that central scalars determine and realise representations
(Theorem 20) is `Skein.QuantumTorus.exists_linearEquiv_of_apply_e_eq` and
`Skein.QuantumTorus.exists_irreducible_apply_e_eq`, proved by spanning over the centre in place of
the tensor factors of Theorem 12 and Lemmas 17–19. The relations of Lemma 13 come from the sign
computation in `Skein.QuantumTorus.exists_centralData`. -/
theorem irreducible_representations_classification_proved (hS : IsOfType Sbar g 0 0) (hp : 1 ≤ p)
    (hgp : 2 < 2 * g + p) (v : Fin p → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F (Fin n)) (q : ℂˣ) {N : ℕ}
    (hN : Odd N) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) N) :
    n = 6 * g + 3 * p - 6 ∧
    ((∀ i, (Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N ∈
        Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
      (∀ j : Fin p, T.punctureElement q (v j) ∈
        Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
      T.totalElement q ∈ Subalgebra.center ℂ (Skein.ChekhovFock ℂ q T.side)) ∧
    ((∀ j : Fin p, (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          (T.endCount (v j) l : ℤ) * (T.endCount (v j) l' : ℤ) *
            edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) ∈ ({1, -1} : Set ℂ)) ∧
      (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) ∈ ({1, -1} : Set ℂ)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
        (∃! d : (Fin n → ℂˣ) × (Fin (p - 1) → ℂˣ) × ℂˣ,
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (d.1 i : ℂ) • 1) ∧
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (d.2.1 j : ℂ) • 1) ∧
          ρ (T.totalElement q) = (d.2.2 : ℂ) • 1) ∧
        ∀ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (x i : ℂ) • 1) →
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) →
          ρ (T.totalElement q) = (h : ℂ) • 1 →
          (∀ j, (c j : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
              (T.endCount (v (j.castLE (Nat.sub_le p 1))) l : ℤ) *
                (T.endCount (v (j.castLE (Nat.sub_le p 1))) l' : ℤ) *
                edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) *
              ∏ l, (x l : ℂ) ^ T.endCount (v (j.castLE (Nat.sub_le p 1))) l) ∧
          (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
              edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) * ∏ l, (x l : ℂ)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V)
      (τ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ W),
      Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) →
      Representation.IsIrreducible (τ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ W) →
        (Nonempty (Representation.Equiv (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V)
            (τ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ W)) ↔
          ∃ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
            ((∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
              (x i : ℂ) • 1) ∧
            (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
            ρ (T.totalElement q) = (h : ℂ) • 1) ∧
            (∀ i, τ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
              (x i : ℂ) • 1) ∧
            (∀ j, τ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
            τ (T.totalElement q) = (h : ℂ) • 1)) ∧
    ∀ (x : Fin n → ℂˣ) (c : Fin (p - 1) → ℂˣ) (h : ℂˣ),
      (∀ j, (c j : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          (T.endCount (v (j.castLE (Nat.sub_le p 1))) l : ℤ) *
            (T.endCount (v (j.castLE (Nat.sub_le p 1))) l' : ℤ) *
            edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) *
          ∏ l, (x l : ℂ) ^ T.endCount (v (j.castLE (Nat.sub_le p 1))) l) →
      (h : ℂ) ^ N = (q : ℂ) ^ (-((N : ℤ) ^ 2) * ∑ l, ∑ l' ∈ Finset.Ioi l,
          edgeForm T.side (Pi.single l 1) (Pi.single l' 1)) * ∏ l, (x l : ℂ) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Skein.ChekhovFock ℂ q T.side →ₐ[ℂ] Module.End ℂ V),
        Representation.IsIrreducible (ρ : Skein.ChekhovFock ℂ q T.side →* Module.End ℂ V) ∧
          (∀ i, ρ ((Skein.ChekhovFock.gen q T.side i : Skein.ChekhovFock ℂ q T.side) ^ N) =
            (x i : ℂ) • 1) ∧
          (∀ j, ρ (T.punctureElement q (v (j.castLE (Nat.sub_le p 1)))) = (c j : ℂ) • 1) ∧
          ρ (T.totalElement q) = (h : ℂ) • 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hq' : IsPrimitiveRoot (q ^ 2) N := IsPrimitiveRoot.coe_units_iff.1 (by simpa using hq)
  have hK := endCount_cast_eq T
  have hone : ∀ S : Finset (Fin n), ∀ l : Fin n,
      ∑ l' ∈ S, (1 : ℤ) * 1 * edgeForm T.side (Pi.single l 1) (Pi.single l' 1) =
        ∑ l' ∈ S, edgeForm T.side (Pi.single l 1) (Pi.single l' 1) := fun S l => by
    simp only [one_mul]
  have hH : Skein.ChekhovFock.weylExponent T.side (fun _ => 1) =
      ∑ l, ∑ l' ∈ Finset.Ioi l, edgeForm T.side (Pi.single l 1) (Pi.single l' 1) :=
    Finset.sum_congr rfl fun l _ => hone _ l
  refine ⟨?_, Skein.ChekhovFock.mem_center_of_punctures T hS hv
    (K := fun j => T.endCount (v j)) hK hq' hN, ⟨fun j => ?_, ?_⟩, fun V _ _ _ ρ hρ => ?_,
    fun V _ _ _ W _ _ _ ρ τ hρ hτ => ?_, fun x c h hc hh => ?_⟩
  · have h := T.card_edges_add_six hS hv
    rw [Nat.card_fin] at h
    omega
  · exact Skein.ChekhovFock.zpow_neg_sq_mul_mem_signs hq' _
  · exact Skein.ChekhovFock.zpow_neg_sq_mul_mem_signs hq' _
  · obtain ⟨x, c, h, ⟨hx, hc, hh⟩, heq, heq₀⟩ := Skein.ChekhovFock.exists_punctureData T hS hv
      (K := fun j => T.endCount (v j)) hK hq' hN ρ hρ
    rw [hH] at heq₀
    obtain ⟨hnt, -⟩ := Skein.ChekhovFock.nontrivial_and_invariant_of_isIrreducible hρ
    have huniq : ∀ {a b : ℂˣ} {z : Skein.ChekhovFock ℂ q T.side},
        ρ z = (a : ℂ) • 1 → ρ z = (b : ℂ) • 1 → a = b := fun ha hb =>
      Units.ext (smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ V) ≠ 0)
        (ha.symm.trans hb))
    refine ⟨⟨(x, c, h), ⟨hx, hc, hh⟩, fun d hd => ?_⟩, fun x' c' h' hx' hc' hh' => ?_⟩
    · exact Prod.ext (funext fun i => huniq (hd.1 i) (hx i))
        (Prod.ext (funext fun j => huniq (hd.2.1 j) (hc j)) (huniq hd.2.2 hh))
    · obtain rfl : x' = x := funext fun i => huniq (hx' i) (hx i)
      obtain rfl : c' = c := funext fun j => huniq (hc' j) (hc j)
      obtain rfl : h' = h := huniq hh' hh
      exact ⟨heq, heq₀⟩
  · constructor
    · rintro ⟨e⟩
      obtain ⟨x, c, h, ⟨hx, hc, hh⟩, -, -⟩ := Skein.ChekhovFock.exists_punctureData T hS hv
        (K := fun j => T.endCount (v j)) hK hq' hN ρ hρ
      exact ⟨x, c, h, ⟨hx, hc, hh⟩,
        fun i => Skein.ChekhovFock.apply_eq_smul_one_of_equiv e (hx i),
        fun j => Skein.ChekhovFock.apply_eq_smul_one_of_equiv e (hc j),
        Skein.ChekhovFock.apply_eq_smul_one_of_equiv e hh⟩
    · rintro ⟨x, c, h, ⟨hx, hc, hh⟩, hx', hc', hh'⟩
      exact Skein.ChekhovFock.nonempty_equiv_of_punctureData T hS hv
        (K := fun j => T.endCount (v j)) hK hq' hN hgp ρ τ hρ hτ _ _ _ hx hc hh hx' hc' hh'
  · rw [← hH] at hh
    obtain ⟨r, ρ, hρ, hx, hc', hh'⟩ :=
      Skein.ChekhovFock.exists_irreducible_of_punctureData T hS hv
      (K := fun j => T.endCount (v j)) hK hq' hN hgp x c h hc hh
    exact ⟨Fin r → ℂ, inferInstance, inferInstance, inferInstance, ρ, hρ, hx, hc', hh'⟩

end QuantumTeichmuller
