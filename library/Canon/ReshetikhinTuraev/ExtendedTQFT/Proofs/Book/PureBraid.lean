/-
Surgery on framed closed braids and on framed pure braids.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Pair
import Canon.Lemmas.Braid.Perm

/-!
# Every framed closed braid presents the manifolds of a framed pure braid

A closed braid one of whose components passes the closure more than once has, up to conjugation,
a crossing of the last strand with its neighbour and no other crossing through which the last
strand leaves its place.  Smoothing that crossing splits the component into two, the last strand
being one of them.  One more strand, framed zero, that runs once around the last strand and once
back around its neighbour undoes the smoothing: the neighbour slides over the last strand, after
which the new strand is a meridian of the last strand alone, and both are deleted.  The last
strand and the new one are pure, so the number of positions that the permutation moves has gone
down.  In the end all strands are pure.

## Main results

* `PureSurgery.exists_mem_presented_split`: the step.
* `PureSurgery.exists_pure`: every manifold presented by a framed braid is presented by a framed
  pure braid.
-/

open Canon Canon.BraidGroup Export.ClosureSurgery

namespace FurtherProofs.PureSurgery

variable {k m n : ℕ} {X : ClosedOrientedManifold 3}

/-! ### Identities in a group with braid relations -/

section Group

variable {G : Type*} [Group G]

/-- Two parallel loops conjugated past one more strand. -/
theorem conj_parallel {b d l : G} (h : b * d * b = d * b * d) (hc : Commute l d) :
    b * l * b⁻¹ * (d * (b * l * b⁻¹) * d⁻¹) = b * d * (l * (b * l * b⁻¹)) * (b * d)⁻¹ := by
  have h1 : b⁻¹ * d * b = d * b * d⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h]
    group
  have h2 : b⁻¹ * d⁻¹ * b⁻¹ = d⁻¹ * b⁻¹ * d⁻¹ := by
    simpa [mul_assoc] using congrArg (·⁻¹) h
  calc b * l * b⁻¹ * (d * (b * l * b⁻¹) * d⁻¹) = b * l * (b⁻¹ * d * b) * l * b⁻¹ * d⁻¹ := by group
    _ = b * (l * d) * b * (d⁻¹ * l) * b⁻¹ * d⁻¹ := by rw [h1]; group
    _ = b * d * l * b * l * (d⁻¹ * b⁻¹ * d⁻¹) := by rw [hc.eq, ← (hc.inv_right).eq]; group
    _ = _ := by rw [← h2]; group

/-- The parallel strand with its meridian, the meridian moved before the two. -/
theorem conj_meridian {a b c d P : G} (h : b * d * b = d * b * d)
    (had : Commute a d) (hcb : Commute c b) (hcd : Commute c d) :
    c * (b * a * b)⁻¹ * (b * d * P * (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹))) =
      (P * (d * b))⁻¹ * (P * (c * a⁻¹) * d ^ 2) * (P * (d * b)) := by
  have h1 : (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)) = d * b := by
    calc (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)) = d⁻¹ * (b * d * b) * b * d⁻¹ := by
          simp only [pow_two]; group
      _ = b * d * b * d⁻¹ := by nth_rw 1 [h]; group
      _ = _ := by rw [h]; group
  calc c * (b * a * b)⁻¹ * (b * d * P * (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)))
      = c * (b * a * b)⁻¹ * (b * d * P * ((b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)))) := by
        simp only [mul_assoc]
    _ = c * b⁻¹ * a⁻¹ * d * P * (d * b) := by rw [h1]; group
    _ = c * b⁻¹ * d⁻¹ * (d * a⁻¹) * d * P * (d * b) := by group
    _ = c * b⁻¹ * d⁻¹ * a⁻¹ * d ^ 2 * P * (d * b) := by
      rw [← had.inv_left.eq]; simp only [pow_two, mul_assoc]
    _ = b⁻¹ * (c * d⁻¹) * a⁻¹ * d ^ 2 * P * (d * b) := by
      rw [hcb.inv_right.eq]; simp only [mul_assoc]
    _ = _ := by rw [hcd.inv_right.eq]; group

/-- The freed strand moved to the last place. -/
theorem conj_freed {a b c d l : G} (h : b * d * b = d * b * d)
    (hab : a * b * a = b * a * b) (had : Commute a d) (hcd : Commute c d) :
    (d * (b⁻¹ * a⁻¹ * l)⁻¹)⁻¹ * (c * (b * a * b)⁻¹ * (d * l * d⁻¹)) * (d * (b⁻¹ * a⁻¹ * l)⁻¹) =
      b⁻¹ * a⁻¹ * l * (c * a⁻¹ * b) * d⁻¹ := by
  have h1 : d⁻¹ * b⁻¹ * d = b * d⁻¹ * b⁻¹ := by
    calc d⁻¹ * b⁻¹ * d = d⁻¹ * b⁻¹ * (d * b * d) * d⁻¹ * b⁻¹ := by group
      _ = _ := by rw [← h]; group
  rw [← hab]
  calc (d * (b⁻¹ * a⁻¹ * l)⁻¹)⁻¹ * (c * (a * b * a)⁻¹ * (d * l * d⁻¹)) * (d * (b⁻¹ * a⁻¹ * l)⁻¹)
      = b⁻¹ * a⁻¹ * l * (d⁻¹ * c) * a⁻¹ * b⁻¹ * (a⁻¹ * d) * a * b := by group
    _ = b⁻¹ * a⁻¹ * l * c * (d⁻¹ * a⁻¹) * b⁻¹ * d * b := by
      rw [had.inv_left.eq, ← hcd.inv_right.eq]; group
    _ = b⁻¹ * a⁻¹ * l * c * a⁻¹ * (d⁻¹ * b⁻¹ * d) * b := by
      rw [← had.inv_inv.eq]; group
    _ = _ := by rw [h1]; group

end Group

/-- Every permutation is the permutation of a braid. -/
theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm (n := n)) := fun π =>
  let ⟨β, hβ⟩ := Braid.BraidGroup.toPerm_surjective n π
  ⟨Bridge.Braid.groupEquiv n β, (Braid.toPerm_groupEquiv β).trans hβ⟩

/-! ### Moves that keep some framings -/

/-- A conjugate of a braid presents the same manifolds, with some framings. -/
theorem exists_mem_conj {β : Canon.BraidGroup n} {φ : Fin n → ℤ} (h : X ∈ presented β φ)
    (g : Canon.BraidGroup n) : ∃ ψ, X ∈ presented (g⁻¹ * β * g) ψ :=
  ⟨φ ∘ toPerm g, by rwa [presented_conj]⟩

/-- A braid whose stabilisation presents a manifold presents it, with some framings. -/
theorem exists_mem_of_stabilization {β : Canon.BraidGroup (n + 1)} {o : Bool}
    {φ : Fin (n + 2) → ℤ} (h : X ∈ presented (stabilization n.succ_pos β o) φ) :
    ∃ ψ, X ∈ presented β ψ := by
  refine ⟨φ ∘ Fin.castSucc, ?_⟩
  rw [← presented_stabilization β _ o]
  convert h using 2
  funext p
  induction p using Fin.lastCases with
  | cast p => simp
  | last =>
    rw [Fin.snoc_last, Function.comp_apply, ← apply_toPerm h (Fin.last n).castSucc,
      (toPerm_stabilization_apply β o).1]

/-- The component of the position beside the last strand, running parallel to the last strand,
which is framed zero, slides off it, with some framings. -/
theorem exists_mem_outerLoop (Z : Canon.BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    {φ : Fin (n + 2) → ℤ} (h0 : φ (Fin.last (n + 1)) = 0)
    (h : X ∈ presented (inclusion (n + 1).le_succ Z * pairLoop n u) φ) :
    ∃ ψ, X ∈ presented (inclusion (n + 1).le_succ Z * outerLoop n u) ψ := by
  classical
  let ψ : Fin (n + 2) → ℤ := Fin.lastCases 0 fun p => φ p.castSucc -
    if (toPerm Z).SameCycle (Fin.last n) p then 2 * (loopWinding Z u).toAdd else 0
  have hψ : ψ (Fin.last (n + 1)) = 0 := Fin.lastCases_last
  refine ⟨ψ, ?_⟩
  rw [← presented_pairSlide, hψ, mul_zero, zpow_zero, mul_one]
  convert h using 2
  funext p
  induction p using Fin.lastCases with
  | last => rw [slideFraming, Fin.lastCases_last, hψ, h0]
  | cast p =>
    rw [slideFraming, Fin.lastCases_castSucc, hψ,
      show ψ p.castSucc = _ from Fin.lastCases_castSucc (motive := fun _ => ℤ) p]
    split_ifs <;> ring

/-! ### Loops of two parallel strands -/

/-- Two strands running parallel: the first one runs alone, then the last one follows a loop. -/
theorem exists_pairLoop_eq (v : FreeGroup (Fin m)) :
    ∃ w, pairLoop m v = inclusion (m + 1).le_succ (FreeGroup.lift (lastLoop m) v) *
      FreeGroup.lift (lastLoop (m + 1)) w := by
  induction v using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp⟩
  | of i => exact ⟨FreeGroup.of i.castSucc, by rw [pairLoop_of]; simp⟩
  | inv_of i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨loopAction (FreeGroup.lift (lastLoop m) (FreeGroup.of i)) w⁻¹, ?_⟩
    rw [map_inv, hw, inclusion_conj, map_inv, map_inv, map_inv]
    group
  | mul x y hx hy =>
    obtain ⟨w, hw⟩ := hx
    obtain ⟨z, hz⟩ := hy
    refine ⟨loopAction (FreeGroup.lift (lastLoop m) y)⁻¹ w * z, ?_⟩
    rw [map_mul, hw, hz, map_mul, map_mul, map_mul, inclusion_conj, map_inv]
    group

/-- The product of generators that carries a position to the last place, on one more strand. -/
theorem toLast_succ_left {j : ℕ} (h : j ≤ n) :
    toLast (n + 1) j = natGen (n + 2) n * inclusion (n + 1).le_succ (toLast n j) := by
  obtain rfl | hj := h.eq_or_lt
  · rw [toLast_succ (j + 1) j.lt_succ_self, toLast_of_le (j + 1) le_rfl, toLast_of_le j le_rfl]
    simp
  · rw [toLast_succ (n + 1) (by omega), toLast_succ_left (show j + 1 ≤ n by omega),
      toLast_succ n hj, map_mul, inclusion_natGen (n + 1).le_succ (by omega), mul_assoc]
termination_by n - j

/-- A loop around one of the first strands passes one more strand by conjugation. -/
theorem lastLoop_castSucc (i : Fin n) :
    lastLoop (n + 1) i.castSucc =
      natGen (n + 2) n * inclusion (n + 1).le_succ (lastLoop n i) * (natGen (n + 2) n)⁻¹ := by
  rw [lastLoop, lastLoop, Fin.val_castSucc, toLast_succ_left (by omega), map_mul, map_mul, map_inv,
    map_pow, inclusion_natGen (n + 1).le_succ (by omega)]
  group

/-- Loops around the first strands pass one more strand by conjugation. -/
theorem outerLoop_eq_conj (u : FreeGroup (Fin n)) :
    outerLoop n u = natGen (n + 2) n * inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) *
      (natGen (n + 2) n)⁻¹ :=
  DFunLike.congr_fun (f := outerLoop n)
    (g := (MulAut.conj (natGen (n + 2) n)).toMonoidHom.comp
      ((inclusion (n + 1).le_succ).comp (FreeGroup.lift (lastLoop n))))
    (FreeGroup.ext_hom _ _ fun i => by simp [outerLoop_of, lastLoop_castSucc]) u

/-- Pair loops around the first strands pass one more strand by conjugation. -/
theorem pairLoop_map_castSucc (v : FreeGroup (Fin m)) :
    pairLoop (m + 1) (FreeGroup.map Fin.castSucc v) =
      natGen (m + 3) m * natGen (m + 3) (m + 1) * inclusion (m + 2).le_succ (pairLoop m v) *
        (natGen (m + 3) m * natGen (m + 3) (m + 1))⁻¹ := by
  refine DFunLike.congr_fun (f := (pairLoop (m + 1)).comp (FreeGroup.map Fin.castSucc))
    (g := (MulAut.conj (natGen (m + 3) m * natGen (m + 3) (m + 1))).toMonoidHom.comp
      ((inclusion (m + 2).le_succ).comp (pairLoop m)))
    (FreeGroup.ext_hom _ _ fun i => ?_) v
  have hbr : natGen (m + 3) m * natGen (m + 3) (m + 1) * natGen (m + 3) m =
    natGen (m + 3) (m + 1) * natGen (m + 3) m * natGen (m + 3) (m + 1) := natGen_braid (by omega)
  have hc : Commute (inclusion (show m + 1 ≤ m + 3 by omega) (lastLoop m i))
      (natGen (m + 3) (m + 1)) := inclusion_commute_natGen _ le_rfl _
  show pairLoop (m + 1) (FreeGroup.map Fin.castSucc (FreeGroup.of i)) =
    natGen (m + 3) m * natGen (m + 3) (m + 1) *
      inclusion (m + 2).le_succ (pairLoop m (FreeGroup.of i)) *
      (natGen (m + 3) m * natGen (m + 3) (m + 1))⁻¹
  simp only [FreeGroup.map.of, pairLoop_of, lastLoop_castSucc, map_mul, map_inv,
    inclusion_inclusion, inclusion_natGen (show m + 2 ≤ m + 3 by omega)
      (show m < m + 2 - 1 by omega)]
  exact conj_parallel hbr hc

/-! ### The step -/

/-- **A crossing of two passes of one component, exchanged for two pure strands.** -/
theorem exists_mem_presented_split (Y : Canon.BraidGroup (k + 1)) (v : FreeGroup (Fin (k + 1)))
    {φ : Fin (k + 2) → ℤ}
    (h : X ∈ presented (FreeGroup.lift (lastLoop (k + 1)) v * inclusion (k + 1).le_succ Y *
      (natGen (k + 2) k)⁻¹) φ) :
    ∃ (u : FreeGroup (Fin (k + 2))) (ψ : Fin (k + 3) → ℤ),
      X ∈ presented (FreeGroup.lift (lastLoop (k + 2)) u *
        (inclusion (show k + 1 ≤ k + 3 by omega) Y * (natGen (k + 3) k ^ 2)⁻¹)) ψ := by
  -- the generators on four more strands
  set a := natGen (k + 4) k with ha
  set b := natGen (k + 4) (k + 1) with hb
  set d := natGen (k + 4) (k + 2) with hd
  set c := inclusion (show k + 1 ≤ k + 4 by omega) Y with hc
  have hab : a * b * a = b * a * b := natGen_braid (by omega)
  have hbd : b * d * b = d * b * d := natGen_braid (by omega)
  have had : Commute a d := commute_natGen (Or.inl le_rfl)
  have hcb : Commute c b := inclusion_commute_natGen _ le_rfl Y
  have hcd : Commute c d := inclusion_commute_natGen _ (by omega) Y
  have ia : ∀ N (hN : N ≤ k + 4), k < N - 1 → inclusion hN (natGen N k) = a := fun N hN h =>
    inclusion_natGen hN h
  have ib : inclusion (k + 3).le_succ (natGen (k + 3) (k + 1)) = b :=
    inclusion_natGen _ (by omega)
  -- a strand framed zero parallel to the last one, with a meridian framed zero
  set P := inclusion (k + 3).le_succ (pairLoop (k + 1) v) with hP
  have h1 : X ∈ presented (P * (c * a⁻¹) * d ^ 2) (Fin.snoc (Fin.snoc φ 0) 0) := by
    obtain ⟨w, hw⟩ := exists_pairLoop_eq v
    set Z := inclusion (k + 1).le_succ Y * (natGen (k + 2) k)⁻¹ with hZ
    rw [mul_assoc, ← hZ, ← presented_pair _ φ (loopAction Z⁻¹ w) (.inl rfl) 0] at h
    convert h using 2
    rw [inclusion_conj, hP, hw, mul_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    congr 1
    rw [show c * a⁻¹ = inclusion (k + 3).le_succ (inclusion (k + 2).le_succ Z) by
      rw [hZ, map_mul, map_mul, map_inv, map_inv, inclusion_inclusion, inclusion_inclusion,
        inclusion_inclusion, ia _ _ (by omega)], ← map_mul]
    congr 1
    simp only [map_mul (inclusion (k + 2).le_succ), map_inv (inclusion (k + 2).le_succ)]
    group
  -- the meridian moved before the two parallel strands
  set Z₁ : Canon.BraidGroup (k + 3) := inclusion (show k + 1 ≤ k + 3 by omega) Y *
    (natGen (k + 3) (k + 1) * natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ with hZ₁
  have hZ₁' : inclusion (k + 3).le_succ Z₁ = c * (b * a * b)⁻¹ := by
    rw [hZ₁, map_mul, map_inv, map_mul, map_mul, inclusion_inclusion, ib, ia _ _ (by omega)]
  set u : FreeGroup (Fin (k + 2)) :=
    FreeGroup.map Fin.castSucc v * FreeGroup.of (Fin.last (k + 1)) with hu
  have hpair : pairLoop (k + 2) u = b * d * P * (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)) := by
    rw [hu, map_mul, pairLoop_map_castSucc, pairLoop_of, lastLoop_castSucc,
      lastLoop_of_succ_eq (k := Fin.last (k + 1)) rfl]
    simp only [Fin.val_last, map_pow, ib]
    rfl
  have h2 := conj_meridian (P := P) hbd had hcb hcd
  have hlast : toPerm (P * (d * b)) (Fin.last (k + 3)) = (Fin.last (k + 2)).castSucc := by
    have h1 : toPerm b (Fin.last (k + 3)) = Fin.last (k + 3) := by
      rw [hb, toPerm_natGen (k + 3) (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (by simp))
    rw [map_mul, map_mul, hP, toPerm_inclusion _ _ (toPerm_pairLoop _), one_mul,
      Equiv.Perm.mul_apply, h1, hd, toPerm_natGen (k + 3) (by omega)]
    exact Equiv.swap_apply_right _ _
  obtain ⟨ψ₁, h3⟩ : ∃ ψ, X ∈ presented (inclusion (k + 3).le_succ Z₁ * outerLoop (k + 2) u) ψ := by
    refine exists_mem_outerLoop Z₁ u (φ := (Fin.snoc (Fin.snoc φ 0) 0 : Fin (k + 4) → ℤ) ∘
      toPerm (P * (d * b))) ?_ ?_
    · rw [Function.comp_apply, hlast]
      exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ (Fin.last (k + 2))).trans
        (Fin.snoc_last (α := fun _ => ℤ) _ _)
    · rw [hZ₁', hpair, h2, presented_conj]
      exact h1
  -- the freed strand moved to the last place and removed
  rw [hZ₁', outerLoop_eq_conj] at h3
  set l := inclusion (k + 3).le_succ (FreeGroup.lift (lastLoop (k + 2)) u) with hl
  obtain ⟨ψ₂, h5⟩ := exists_mem_conj h3 (d * (b⁻¹ * a⁻¹ * l)⁻¹)
  rw [← hd, conj_freed hbd hab had hcd] at h5
  set W : Canon.BraidGroup (k + 3) := (natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹ *
    FreeGroup.lift (lastLoop (k + 2)) u * (inclusion (show k + 1 ≤ k + 3 by omega) Y *
      (natGen (k + 3) k)⁻¹ * natGen (k + 3) (k + 1)) with hW
  obtain ⟨ψ₃, h6⟩ : ∃ ψ, X ∈ presented W ψ := by
    refine exists_mem_of_stabilization (o := false) (φ := ψ₂) ?_
    convert h5 using 2
    rw [stabilization, hW]
    simp only [map_mul, map_inv, inclusion_inclusion, ib, ia _ _ (show k < k + 3 - 1 by omega),
      cond_false, ← hl]
    rw [← natGen_val]
    rfl
  obtain ⟨ψ₄, h7⟩ := exists_mem_conj h6 ((natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹)
  refine ⟨u, ψ₄, ?_⟩
  convert h7 using 2
  rw [hW]
  group

/-- A crossing of the last strand with its neighbour moves one position more. -/
theorem card_support_inclusion_lt (Y : Canon.BraidGroup (k + 1)) :
    (toPerm (inclusion (show k + 1 ≤ k + 3 by omega) Y)).support.card <
      (toPerm (inclusion (k + 1).le_succ Y * natGen (k + 2) k)).support.card := by
  have h1 : (toPerm (inclusion (show k + 1 ≤ k + 3 by omega) Y)).support ⊆
      (toPerm Y).support.map (Fin.castLEEmb (by omega)) := fun i hi => by
    rw [Equiv.Perm.mem_support] at hi
    have hlt : (i : ℕ) < k + 1 := by
      by_contra h
      exact hi ((toPerm_inclusion_apply _ Y).2 i (not_lt.1 h))
    refine Finset.mem_map.2 ⟨⟨i, hlt⟩, Equiv.Perm.mem_support.2 fun h => hi ?_, Fin.ext rfl⟩
    have := (toPerm_inclusion_apply (show k + 1 ≤ k + 3 by omega) Y).1 ⟨i, hlt⟩
    rw [h] at this
    exact this
  have h2 : insert (Fin.last (k + 1)) ((toPerm Y).support.map Fin.castSuccEmb) ⊆
      (toPerm (inclusion (k + 1).le_succ Y * natGen (k + 2) k)).support := by
    have hs : toPerm (natGen (k + 2) k) = Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) :=
      toPerm_natGen (k + 1) (by omega)
    intro i hi
    rw [Equiv.Perm.mem_support, map_mul, hs, Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Equiv.swap_apply_right, toPerm_inclusion_castSucc]
      exact Fin.castSucc_ne_last _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      rw [Fin.coe_castSuccEmb]
      by_cases hjk : j = Fin.last k
      · rw [hjk, Equiv.swap_apply_left, toPerm_inclusion_last]
        exact (Fin.castSucc_ne_last _).symm
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hjk (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last _), toPerm_inclusion_castSucc]
        exact fun h => (Equiv.Perm.mem_support.1 hj) (Fin.castSucc_injective _ h)
  refine (Finset.card_le_card h1).trans_lt (lt_of_lt_of_le ?_ (Finset.card_le_card h2))
  rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_map]
  · exact Nat.lt_succ_self _
  · rw [Finset.mem_map]
    rintro ⟨j, -, hj⟩
    exact Fin.castSucc_ne_last _ hj

/-- **Every manifold presented by a framed braid is presented by a framed pure braid**, on at
least one strand. -/
theorem exists_pure {β : Canon.BraidGroup n} {φ : Fin n → ℤ} (h : X ∈ presented β φ) :
    ∃ (m : ℕ) (γ : Canon.BraidGroup (m + 1)) (ψ : Fin (m + 1) → ℤ),
      toPerm γ = 1 ∧ X ∈ presented γ ψ := by
  generalize hN : (toPerm β).support.card = N
  induction N using Nat.strong_induction_on generalizing n β φ with
  | _ N ih =>
    by_cases hβ : ∀ i, toPerm β i = i
    · obtain _ | n := n
      · exact ⟨0, inclusion (Nat.le_succ 0) β, Fin.snoc φ 1,
          toPerm_inclusion _ _ (Equiv.ext hβ), by rwa [presented_inclusion β φ (.inl rfl)]⟩
      · exact ⟨n, β, φ, Equiv.ext hβ, h⟩
    push Not at hβ
    obtain ⟨j, hj⟩ := hβ
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
      have h1 := j.isLt
      have h2 := (toPerm β j).isLt
      have h3 : (toPerm β j : ℕ) ≠ j := fun h => hj (Fin.ext h)
      omega⟩
    -- a conjugate that moves the last position but one to the last
    obtain ⟨π, hπ₁, hπ₂⟩ : ∃ π : Equiv.Perm (Fin (k + 2)), π (Fin.last k).castSucc = j ∧
        π (Fin.last (k + 1)) = toPerm β j := by
      set a := (Fin.last k).castSucc
      have hab : a ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
      refine ⟨Equiv.swap (Equiv.swap a j (Fin.last (k + 1))) (toPerm β j) * Equiv.swap a j,
        ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => hab ?_) hj.symm
        exact (Equiv.swap a j).injective ((Equiv.swap_apply_left a j).trans h)
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    obtain ⟨g, rfl⟩ := toPerm_surjective (k + 2) π
    obtain ⟨φ', h'⟩ := exists_mem_conj h g
    have hs : toPerm (natGen (k + 2) k) = Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) :=
      toPerm_natGen (k + 1) (by omega)
    obtain ⟨x, hx⟩ := exists_ofCombed_of_fixes_last (n := k + 1)
      (g := g⁻¹ * β * g * natGen (k + 2) k) (by
        simp only [map_mul, map_inv, hs, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ₁]
        rw [← hπ₂, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
    rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, ofCombed_inl, ofCombed_inr] at hx
    obtain ⟨u, ψ, hψ⟩ := exists_mem_presented_split (X := X) x.right x.left (φ := φ') (by
      rw [hx, mul_inv_cancel_right]
      exact h')
    refine ih _ ?_ hψ rfl
    have hsq : toPerm (natGen (k + 3) k ^ 2)⁻¹ = 1 := by rw [map_inv, toPerm_natGen_sq, inv_one]
    rw [← hN, map_mul, map_mul, hsq, mul_one, toPerm_lift_lastLoop, one_mul]
    refine (card_support_inclusion_lt x.right).trans_eq ?_
    have e : toPerm (inclusion (k + 1).le_succ x.right * natGen (k + 2) k) =
        (toPerm g)⁻¹ * toPerm β * (toPerm g)⁻¹⁻¹ := by
      rw [inv_inv, ← map_inv, ← map_mul, ← map_mul,
        ← mul_inv_cancel_right (g⁻¹ * β * g) (natGen (k + 2) k), ← hx, map_mul, map_mul, map_mul,
        toPerm_lift_lastLoop, one_mul, map_inv, hs, Equiv.swap_inv]
    rw [e, Equiv.Perm.card_support_conj]

end FurtherProofs.PureSurgery
