import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic

/-!
# Renumbering glued tetrahedra

Renumbering the tetrahedra and the corners of each gives a homeomorphic glued space. The two
renumberings used by checked lists of moves exchange two tetrahedra, or permute the corners of one.

## Main results

* `Canon.GluedTetrahedra.nonempty_homeomorph_of_isRelabelling`
* `Canon.GluedTetrahedra.nonempty_homeomorph_exchange`,
  `Canon.GluedTetrahedra.nonempty_homeomorph_twist`
-/

noncomputable section

open Set

namespace Canon.GluedTetrahedra

variable {A B : Table}

/-- The weights with corners moved by a permutation. -/
def permute (ρ : Equiv.Perm (Fin 4)) (w : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => w.1 (ρ.symm b), fun _ => w.2.1 _, (Equiv.sum_comp ρ.symm w.1).trans w.2.2⟩

theorem continuous_permute (ρ : Equiv.Perm (Fin 4)) : Continuous (permute ρ) :=
  Continuous.subtype_mk
    (continuous_pi fun b => (continuous_apply (ρ.symm b)).comp continuous_subtype_val)
    fun w => (permute ρ w).2

theorem permute_corner (ρ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    permute ρ (corner a) = corner (ρ a) := by
  refine Subtype.ext (funext fun b => ?_)
  simp [permute, corner, Pi.single_apply, Equiv.symm_apply_eq]

/-- Tetrahedra of `B` are those of `A` renumbered by `e`, with corners moved by `ρ`. -/
structure IsRelabelling (A B : Table) (e : Fin A.length ≃ Fin B.length)
    (ρ : Fin A.length → Equiv.Perm (Fin 4)) : Prop where
  target_eq : ∀ (n : Fin A.length) (a : Fin 4),
    target B (e n) (ρ n a) < B.length ↔ target A n a < A.length
  map_target : ∀ (n : Fin A.length) (a : Fin 4) (h : target A n a < A.length),
    target B (e n) (ρ n a) = e ⟨_, h⟩
  map_across : ∀ (n : Fin A.length) (a : Fin 4) (h : target A n a < A.length) b,
    across B (e n) (ρ n a) (ρ n b) = ρ ⟨_, h⟩ (across A n a b)
  map_ideal : ∀ (n : Fin A.length) (a : Fin 4), isIdeal B (e n) (ρ n a) = isIdeal A n a

namespace IsRelabelling

variable {e : Fin A.length ≃ Fin B.length} {ρ : Fin A.length → Equiv.Perm (Fin 4)}

/-- A renumbering undone is one. -/
protected theorem symm (h : IsRelabelling A B e ρ) :
    IsRelabelling B A e.symm fun m => (ρ (e.symm m)).symm where
  target_eq m b := by simpa using (h.target_eq (e.symm m) ((ρ (e.symm m)).symm b)).symm
  map_target m b hb := by
    obtain ⟨n, rfl⟩ := e.surjective m
    obtain ⟨a, rfl⟩ := (ρ n).surjective b
    have ha := (h.target_eq n a).1 hb
    simp only [Equiv.symm_apply_apply]
    have : (⟨_, hb⟩ : Fin B.length) = e ⟨_, ha⟩ := Fin.ext (h.map_target n a ha)
    rw [this, Equiv.symm_apply_apply]
  map_across m b hb c := by
    obtain ⟨n, rfl⟩ := e.surjective m
    obtain ⟨a, rfl⟩ := (ρ n).surjective b
    obtain ⟨d, rfl⟩ := (ρ n).surjective c
    have ha := (h.target_eq n a).1 hb
    have : (⟨_, hb⟩ : Fin B.length) = e ⟨_, ha⟩ := Fin.ext (h.map_target n a ha)
    simp [this, h.map_across n a ha d]
  map_ideal m b := by
    simpa using (h.map_ideal (e.symm m) ((ρ (e.symm m)).symm b)).symm

/-- A renumbering of the points respects the gluings. -/
theorem respects (h : IsRelabelling A B e ρ) :
    Respects fun q : Point A => (Quot.mk _ (e q.1, permute (ρ q.1) q.2) : Closed B) := by
  rintro ⟨n, w⟩ ⟨n', w'⟩ ⟨a, ha, hn, hw⟩
  have hlt : target A n a < A.length := hn ▸ n'.isLt
  obtain rfl : n' = ⟨_, hlt⟩ := Fin.ext hn
  refine Quot.sound ⟨ρ n a, by simpa [permute] using ha, (h.map_target n a hlt).symm, fun c => ?_⟩
  obtain ⟨b, rfl⟩ := (ρ n).surjective c
  simpa [permute, h.map_across n a hlt b] using hw b

end IsRelabelling

/-- A renumbering gives homeomorphic glued spaces. -/
theorem nonempty_homeomorph_of_isRelabelling {e : Fin A.length ≃ Fin B.length}
    {ρ : Fin A.length → Equiv.Perm (Fin 4)} (h : IsRelabelling A B e ρ) :
    Nonempty (Space A ≃ₜ Space B) := by
  refine nonempty_homeomorph_of_maps _ _ h.respects h.symm.respects ?_ ?_ (fun q => ?_)
    (fun q => ?_) (fun n a ha => ?_) (fun m b hb => ?_)
  · exact continuous_of_forall_cell fun i =>
      continuous_quot_mk.comp ((continuous_const (y := e i)).prodMk (continuous_permute (ρ i)))
  · exact continuous_of_forall_cell fun i => continuous_quot_mk.comp
      ((continuous_const (y := e.symm i)).prodMk (continuous_permute (ρ (e.symm i)).symm))
  · exact congrArg (Quot.mk _) (Prod.ext (by simp) (Subtype.ext (funext fun b => by
      simp [permute])))
  · exact congrArg (Quot.mk _) (Prod.ext (by simp) (Subtype.ext (funext fun b => by
      simp [permute])))
  · exact ⟨e n, ρ n a, by rw [h.map_ideal]; exact ha, by simp [permute_corner]⟩
  · exact ⟨e.symm m, (ρ (e.symm m)).symm b, by rw [h.symm.map_ideal]; exact hb,
      by simp [permute_corner]⟩

/-- The tetrahedron of an entry. -/
theorem encode_div (u : ℕ) (f : Fin 4 → Fin 4) : (u * 256 + encode f) / 256 = u := by
  have := encode_lt f
  omega

/-- The code of an entry. -/
theorem encode_mod (u : ℕ) (f : Fin 4 → Fin 4) : (u * 256 + encode f) % 256 = encode f := by
  have := encode_lt f
  omega

/-- Codes are their own remainders. -/
@[simp] theorem encode_mod_self (f : Fin 4 → Fin 4) : encode f % 256 = encode f :=
  Nat.mod_eq_of_lt (encode_lt f)

/-- The corners marked by a sum of their powers of two. -/
theorem testBit_maskSum (m : Fin 4 → Bool) (a : Fin 4) :
    (([0, 1, 2, 3].map fun b : Fin 4 => if m b then 2 ^ b.val else 0).sum).testBit a = m a := by
  rcases h0 : m 0 <;> rcases h1 : m 1 <;> rcases h2 : m 2 <;> rcases h3 : m 3 <;>
    fin_cases a <;> simp [h0, h1, h2, h3] <;> decide

/-- The entries of a table with a map applied to every entry. -/
def mapEntries (φ : ℕ → (Fin 4 → Fin 4) → ℕ) (X : Cell) : Cell :=
  Cell.mk' (fun a => φ (X.face a / 256) (permOf (X.face a % 256))) X.ideal

/-- The table with the tetrahedra `i` and `j` exchanged. -/
def exchange (A : Table) (i j : ℕ) : Table :=
  ((A.set i (A.getD j default)).set j (A.getD i default)).map
    (mapEntries fun u f => entry (if u = i then j else if u = j then i else u) f)

/-- Exchanging two tetrahedra gives a homeomorphic glued space. -/
theorem nonempty_homeomorph_exchange {i j : ℕ} (hi : i < A.length) (hj : j < A.length) :
    Nonempty (Space A ≃ₜ Space (exchange A i j)) := by
  have hlen : (exchange A i j).length = A.length := by simp [exchange]
  let σ := Equiv.swap (⟨i, hi⟩ : Fin A.length) ⟨j, hj⟩
  let e := σ.trans (finCongr hlen.symm)
  have hσ : ∀ n : Fin A.length,
      ((σ n : Fin A.length) : ℕ) = if (n : ℕ) = i then j else if (n : ℕ) = j then i else n := by
    intro n
    simp only [σ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all
  have hget : ∀ n : Fin A.length, (exchange A i j).getD (σ n : ℕ) default = mapEntries
      (fun u f => entry (if u = i then j else if u = j then i else u) f) (A.getD n default) := by
    intro n
    have hm := (σ n).isLt
    have hn := n.isLt
    rw [hσ n] at hm ⊢
    simp only [exchange, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set,
      List.length_set]
    split_ifs <;> simp_all
  have hface : ∀ n : Fin A.length, ∀ a, ((exchange A i j).getD (σ n : ℕ) default).face a =
      entry (if target A n a = i then j else if target A n a = j then i else target A n a)
        (across A n a) := fun n a => by rw [hget, mapEntries, Cell.face_mk']; rfl
  have hlt : ∀ u : ℕ, (if u = i then j else if u = j then i else u) < A.length ↔ u < A.length :=
    fun u => by split_ifs <;> omega
  refine nonempty_homeomorph_of_isRelabelling (e := e) (ρ := fun _ => Equiv.refl _) ⟨?_, ?_, ?_, ?_⟩
  · intro n a
    rw [Equiv.refl_apply, show ((e n : Fin _) : ℕ) = σ n from rfl, target_eq _ (hface n a), hlen,
      hlt]
  · intro n a h
    rw [Equiv.refl_apply, show ((e n : Fin _) : ℕ) = σ n from rfl, target_eq _ (hface n a)]
    exact (hσ ⟨_, h⟩).symm
  · intro n a h b
    rw [show ((e n : Fin _) : ℕ) = σ n from rfl]
    simp [across_eq _ (hface n a)]
  · intro n a
    rw [Equiv.refl_apply, show ((e n : Fin _) : ℕ) = σ n from rfl, isIdeal, hget]
    rfl

/-- The table with the corners of tetrahedron `i` moved by `ρ`, of inverse `ρ'`. -/
def twist (A : Table) (i : ℕ) (ρ ρ' : Fin 4 → Fin 4) : Table :=
  let g := fun u f => entry u (if u = i then ρ ∘ f else f)
  let X := mapEntries g (A.getD i default)
  (A.map (mapEntries g)).set i (Cell.mk'
    (fun a => entry (X.face (ρ' a) / 256) (permOf (X.face (ρ' a) % 256) ∘ ρ'))
    (([0, 1, 2, 3].map fun a : Fin 4 => if X.ideal.testBit (ρ' a) then 2 ^ a.val else 0).sum))

/-- Permuting the corners of one tetrahedron gives a homeomorphic glued space. -/
theorem nonempty_homeomorph_twist {i : ℕ} (ρ : Equiv.Perm (Fin 4)) (hi : i < A.length) :
    Nonempty (Space A ≃ₜ Space (twist A i ρ ρ.symm)) := by
  set B := twist A i ρ ρ.symm
  have hlen : B.length = A.length := by simp [B, twist]
  let r : Fin A.length → Equiv.Perm (Fin 4) := fun n =>
    if (n : ℕ) = i then ρ else Equiv.refl _
  let g := fun u f => entry u (if u = i then ρ ∘ f else f)
  have hget : ∀ n : Fin A.length, B.getD n default = if (n : ℕ) = i then Cell.mk'
      (fun a => entry ((mapEntries g (A.getD i default)).face (ρ.symm a) / 256)
        (permOf ((mapEntries g (A.getD i default)).face (ρ.symm a) % 256) ∘ ρ.symm))
      (([0, 1, 2, 3].map fun a : Fin 4 => if (A.getD i default).ideal.testBit (ρ.symm a)
        then 2 ^ a.val else 0).sum)
      else mapEntries g (A.getD n default) := by
    intro n
    have hn := n.isLt
    simp only [B, twist, List.getD_eq_getElem?_getD, List.getElem?_set, List.getElem?_map,
      List.length_map]
    by_cases h : (n : ℕ) = i
    · subst h
      simp [hn, mapEntries, g]
    · simp [Ne.symm h, h, hn, g]
  have hface : ∀ (n : Fin A.length) (a : Fin 4), (B.getD n default).face (r n a) =
      entry (target A n a) ((if target A n a = i then ρ else Equiv.refl _ : Equiv.Perm (Fin 4)) ∘
        across A n a ∘ (r n).symm) := by
    intro n a
    rw [hget]
    by_cases h : (n : ℕ) = i
    · rw [if_pos h]
      simp only [h, if_true, Cell.face_mk', r, Equiv.symm_apply_apply, mapEntries, g, target,
        across]
      split_ifs <;> simp [entry, encode_div, Function.comp_assoc]
    · simp only [h, if_false, r, Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl,
        Function.comp_id, mapEntries, Cell.face_mk', g, target, across]
      split_ifs <;> simp only [*, if_true, if_false, Equiv.coe_refl, Function.id_comp]
  refine nonempty_homeomorph_of_isRelabelling (e := finCongr hlen.symm) (ρ := r) ⟨?_, ?_, ?_, ?_⟩
  · intro n a
    rw [finCongr_apply, Fin.val_cast, target_eq _ (hface n a), hlen]
  · intro n a h
    simp [target_eq _ (hface n a)]
  · intro n a h b
    simp only [finCongr_apply, Fin.val_cast, across_eq _ (hface n a), Function.comp_apply,
      Equiv.symm_apply_apply, r]
  · intro n a
    rw [finCongr_apply, Fin.val_cast, isIdeal, isIdeal, hget]
    by_cases h : (n : ℕ) = i
    · subst h
      rw [if_pos rfl, Cell.ideal_mk', testBit_maskSum]
      simp [r]
    · simp [h, r, mapEntries]

end Canon.GluedTetrahedra

end
