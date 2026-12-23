import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarWords

/-!
# Planar collections of blocks evaluate

Contractions of neighbours and along edges between different blocks keep a collection planar, and
a planar collection that still has half-edges admits one of them. So it contracts to a scalar.

## Main results

* `Canon.StringNet.Block.exists_evaluates`: a planar collection of blocks has a value.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

omit [PivotalCategory C] in
/-- A block with a given word. -/
theorem exists_eq_mk (B : Block F) {v : List (TangleEnd κ)} (h : B.word = v) :
    ∃ φ, B = ⟨v, φ⟩ := by
  obtain ⟨w, φ⟩ := B
  cases h
  exact ⟨φ, rfl⟩

/-- A block can be rotated to every rotation of its word. -/
theorem exists_isRotation (B : Block F) {v : List (TangleEnd κ)} (h : B.word ~r v) :
    ∃ B', IsRotation B B' ∧ B'.word = v := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨w, φ⟩ := B
  obtain ⟨φ', e⟩ := exists_eq_mk (⟨w, φ⟩ : Block F)
    (List.take_append_drop (n % w.length) w).symm
  exact ⟨_, e ▸ IsRotation.rotate _ _ φ', List.rotate_eq_drop_append_take_mod.symm⟩

/-- A planar collection of blocks contracts to a scalar. -/
theorem exists_evaluates (S : List (Block F)) (h : PlanarWords.IsPlanar (S.map word)) :
    ∃ z, Evaluates S z := by
  classical
  generalize hn : (S.map word).flatten.length = n
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hnil : (S.map word).flatten = []
  · have : ∃ zs : List (End (𝟙_ C)), S = zs.map fun z => (⟨[], z⟩ : Block F) := by
      clear ih hn h
      induction S with
      | nil => exact ⟨[], rfl⟩
      | cons B S ih =>
        simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at hnil
        obtain ⟨φ, rfl⟩ := exists_eq_mk B hnil.1
        obtain ⟨zs, rfl⟩ := ih hnil.2
        exact ⟨φ :: zs, rfl⟩
    obtain ⟨zs, rfl⟩ := this
    exact ⟨_, .scalar zs⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hnil
  obtain ⟨w₀, hw, haw⟩ := List.mem_flatten.1 ha
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hw
  -- bring the block of the half-edge to the front, the half-edge last
  obtain ⟨l, r, hlr⟩ := List.append_of_mem haw
  have h' : PlanarWords.IsPlanar ((l ++ a :: r) :: (S.erase B).map word) := by
    have := h.perm ((List.perm_cons_erase hB).map word)
    rwa [List.map_cons, hlr] at this
  have hlen : (S.map word).flatten.length =
      ((l ++ a :: r) :: (S.erase B).map word).flatten.length := by
    have := ((List.perm_cons_erase hB).map word).flatten.length_eq
    rwa [List.map_cons, hlr] at this
  have hS : Similar S (B :: S.erase B) := .of_perm (List.perm_cons_erase hB)
  by_cases hsep : ∀ b ∈ l ++ a :: r, b.flip ∈ l ++ a :: r
  · -- the word is closed under reversal: it has neighbours to close
    have hrot : l ++ a :: r ~r a :: (r ++ l) := by
      simpa using List.isRotated_append (l := l) (l' := a :: r)
    obtain ⟨m, r', hmr⟩ : ∃ m r', r ++ l = m ++ a.flip :: r' :=
      List.append_of_mem ((List.mem_cons.1 (hrot.mem_iff.1 (hsep a (by simp)))).resolve_left
        (PlanarWords.flip_ne a))
    rw [hmr] at hrot
    obtain ⟨d, u, hu⟩ := PlanarWords.IsPlanar.exists_neighbours m.length rfl
      (h'.of_isRotated hrot) fun b hb => hrot.mem_iff.1 (hsep b (hrot.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_append_left _ hb))))
    have hu' : l ++ a :: r ~r u ++ [d, d.flip] := hrot.trans hu
    obtain ⟨B₁, hB₁, e₁⟩ := exists_isRotation B
      (show B.word ~r u ++ ([d, d.flip] ++ []) by rwa [hlr, List.append_nil])
    obtain ⟨φ, rfl⟩ := exists_eq_mk B₁ e₁
    have hpl : PlanarWords.IsPlanar (u :: (S.erase B).map word) :=
      (h'.of_isRotated hu').close
    have hlt : (u :: (S.erase B).map word).flatten.length < n := by
      have := hu'.perm.length_eq
      simp at this hlen hn ⊢
      omega
    obtain ⟨z, hz⟩ := ih _ hlt (apply u [] (t := []) φ (capEnd F d) :: S.erase B)
      (by simpa [apply] using hpl) (by simp [apply])
    exact ⟨z, .similar (hS.trans (Similar.of_isRotation hB₁ _)) (.step (.close u d φ _) hz)⟩
  · -- an edge leaves for another block
    push Not at hsep
    obtain ⟨b, hb, hbn⟩ := hsep
    obtain ⟨l', r'', hlr'⟩ := List.append_of_mem hb
    have hrot : l ++ a :: r ~r (r'' ++ l') ++ [b] := by
      rw [hlr']
      simpa using List.isRotated_append (l := l' ++ [b]) (l' := r'')
    obtain ⟨w', hw', hbw⟩ : ∃ w' ∈ (S.erase B).map word, b.flip ∈ w' := by
      have := h'.flip_mem b (List.mem_append_left _ hb)
      rw [List.flatten_cons, List.mem_append] at this
      exact List.mem_flatten.1 (this.resolve_left hbn)
    obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hw'
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hbw
    have hrot' : B'.word ~r b.flip :: (q ++ p) := by
      rw [hpq]
      simpa using List.isRotated_append (l := p) (l' := b.flip :: q)
    obtain ⟨B₁, hB₁, e₁⟩ := exists_isRotation B
      (show B.word ~r (r'' ++ l') ++ ([b] ++ []) by rwa [hlr, List.append_nil])
    obtain ⟨φ, rfl⟩ := exists_eq_mk B₁ e₁
    obtain ⟨B₂, hB₂, e₂⟩ := exists_isRotation B' hrot'
    obtain ⟨ψ, rfl⟩ := exists_eq_mk B₂ e₂
    set R := (S.erase B).erase B'
    have hp2 : ((S.erase B).map word).Perm (B'.word :: R.map word) :=
      ((List.perm_cons_erase hB').map word)
    have hpl : PlanarWords.IsPlanar (((r'' ++ l') ++ (q ++ p)) :: R.map word) :=
      (((h'.of_isRotated hrot).perm ((hp2.cons _).trans (.swap ..))).of_isRotated
        hrot' |>.perm (.swap ..)).join
    have hlt : (((r'' ++ l') ++ (q ++ p)) :: R.map word).flatten.length < n := by
      have h1 := hrot.perm.length_eq
      have h2 := hrot'.perm.length_eq
      have h3 := hp2.flatten.length_eq
      simp at h1 h2 h3 hlen hn ⊢
      omega
    obtain ⟨z, hz⟩ := ih _ hlt (apply (r'' ++ l') [] φ (bend b (q ++ p) ψ) :: R)
      (by simpa [apply] using hpl) (by simp [apply])
    refine ⟨z, .similar ?_ (.step (.join _ b _ φ ψ R) hz)⟩
    refine hS.trans ((Similar.of_isRotation hB₁ _).trans (.cons _ ?_))
    exact (Similar.of_perm (List.perm_cons_erase hB')).trans (Similar.of_isRotation hB₂ _)

end Canon.StringNet.Block
