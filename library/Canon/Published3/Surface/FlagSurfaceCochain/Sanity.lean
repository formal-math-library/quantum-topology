import Canon.Lemmas.Links3.Surface.FlagSurfaceCochain
import Canon.Lemmas.Links3.Surface.SmallFlagSurface
import Canon.Published3.CombinatorialMap.ChainComplex
import Canon.Published3.Surface.FlagSurfaceCochain
import Canon.Published3.Surface.Pseudosurface
import Canon.CombinatorialMap.Homology

/-!
# Tests for the cochains modulo 2 of a surface given by flags

The incidence numbers of three closed surfaces with one edge, the values of the coboundary maps at
edges and faces, the coboundary of a coboundary, and the comparison with the coboundary maps of
incidence sets and with the chain complexes of a combinatorial map.
-/

namespace Published3.FlagSurfaceCochainSanity

open SmallFlagSurface

variable {Φ : Type*}

/-! ### Incidence numbers -/

/-- The incidence number from a list of the flags of both cells. -/
private theorem incidence_eq [Fintype Φ] [DecidableEq Φ] (S : FlagSurface Φ) {k : Fin 2}
    {b : S.Cell k.castSucc} {c : S.Cell k.succ} (p : Φ → Prop) [DecidablePred p]
    (h : ∀ x, S.cellOf k.castSucc x = b ∧ S.cellOf k.succ x = c ↔ p x) :
    S.incidence k b c =
      (({x | p x} : Finset Φ).image fun x => ({x, S.switch (![2, 0] k) x} : Finset Φ)).card := by
  have hc : Function.Injective fun s : Finset Φ => (s : Set Φ) := Finset.coe_injective
  rw [FlagSurface.incidence, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hc]
  congr 1
  ext s
  simp [h]

/-- Value: both ends of the edge of the projective plane are at its only vertex. -/
theorem incidence_projectivePlane_zero (x y : Bool × Bool) :
    projectivePlane.incidence 0 (projectivePlane.cellOf 0 x) (projectivePlane.cellOf 1 y) = 2 :=
  (incidence_eq _ (fun _ => True) fun _ =>
    iff_true_intro ⟨cellOf_projectivePlane _ _ _, cellOf_projectivePlane _ _ _⟩).trans (by decide)

/-- Value: both sides of the face of the projective plane are on its only edge. -/
theorem incidence_projectivePlane_one (x y : Bool × Bool) :
    projectivePlane.incidence 1 (projectivePlane.cellOf 1 x) (projectivePlane.cellOf 2 y) = 2 :=
  (incidence_eq _ (fun _ => True) fun _ =>
    iff_true_intro ⟨cellOf_projectivePlane _ _ _, cellOf_projectivePlane _ _ _⟩).trans (by decide)

/-- Value: a segment on the sphere has one end at each of its two vertices. -/
theorem incidence_segment_zero (x y : Bool × Bool) :
    segment.incidence 0 (segment.cellOf 0 x) (segment.cellOf 1 y) = 1 := by
  refine (incidence_eq _ (fun z => (z.1 == z.2) = (x.1 == x.2)) fun z => ?_).trans ?_
  · exact (and_iff_left (cellOf_segment (by decide) z y)).trans cellOf_segment_zero
  · clear y
    revert x
    decide

/-- Value: a segment on the sphere has the face on both sides. -/
theorem incidence_segment_one (x y : Bool × Bool) :
    segment.incidence 1 (segment.cellOf 1 x) (segment.cellOf 2 y) = 2 :=
  (incidence_eq _ (fun _ => True) fun _ => iff_true_intro
    ⟨cellOf_segment (by decide) _ _, cellOf_segment (by decide) _ _⟩).trans (by decide)

/-- Value: a loop on the sphere has both ends at its vertex. -/
theorem incidence_loop_zero (x y : Bool × Bool) :
    loop.incidence 0 (loop.cellOf 0 x) (loop.cellOf 1 y) = 2 :=
  (incidence_eq _ (fun _ => True) fun _ => iff_true_intro
    ⟨cellOf_loop (by decide) _ _, cellOf_loop (by decide) _ _⟩).trans (by decide)

/-- Value: a loop on the sphere is a side of each of the two faces. -/
theorem incidence_loop_one (x y : Bool × Bool) :
    loop.incidence 1 (loop.cellOf 1 x) (loop.cellOf 2 y) = 1 := by
  refine (incidence_eq _ (fun z => z.1 = y.1) fun z => ?_).trans ?_
  · exact (and_iff_right (cellOf_loop (by decide) z x)).trans cellOf_loop_two
  · clear x
    revert y
    decide

/-! ### The coboundary maps -/

/-- **The value at an edge** is the sum of the values at its two ends. -/
theorem coboundary_edge [Finite Φ] (S : FlagSurface Φ) (f : S.Cell 0 → ZMod 2) (x : Φ) :
    S.coboundary 0 f (S.cellOf 1 x) = f (S.cellOf 0 x) + f (S.cellOf 0 (S.switch 0 x)) :=
  FlagSurface.coboundary_zero_apply f x

/-- **The value at a face** is the sum of the values at its sides, which a turn round the face meets
one after the other. -/
theorem coboundary_face [Finite Φ] (S : FlagSurface Φ) (f : S.Cell 1 → ZMod 2) (x : Φ) :
    S.coboundary 1 f (S.cellOf 2 x) =
      ∑ i ∈ Finset.range (Function.minimalPeriod (S.switch 1 ∘ S.switch 0) x),
        f (S.cellOf 1 ((S.switch 1 ∘ S.switch 0)^[i] x)) :=
  FlagSurface.coboundary_one_apply f x

/-- **The coboundary of a coboundary is zero.** -/
theorem coboundary_coboundary [Finite Φ] (S : FlagSurface Φ) (f : S.Cell 0 → ZMod 2) :
    S.coboundary 1 (S.coboundary 0 f) = 0 :=
  FlagSurface.coboundary_coboundary f

/-- **Comparison with incidence sets.** Only the cells with an odd incidence number matter: the
coboundary is the one of the sets of these cells. -/
theorem coboundary_eq_coboundaryModTwo [Finite Φ] (S : FlagSurface Φ) (k : Fin 2)
    (sides : S.Cell k.succ → Finset (S.Cell k.castSucc))
    (h : ∀ b c, b ∈ sides c ↔ Odd (S.incidence k b c)) :
    S.coboundary k = coboundaryModTwo sides := by
  classical
  have := Fintype.ofFinite (S.Cell k.castSucc)
  refine LinearMap.ext fun f => funext fun c => ?_
  have hs : sides c = ({b | Odd (S.incidence k b c)} : Finset _) := by
    ext b
    simp [h]
  rw [FlagSurface.coboundary_apply, finsum_eq_sum_of_fintype, coboundaryModTwo, LinearMap.pi_apply,
    LinearMap.sum_apply, hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [ZMod.natCast_eq_one_iff_odd.2 hb, one_mul]
    rfl
  · rw [ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 hb), zero_mul]

/-- Example: both coboundary maps of the projective plane are zero, so the function with value one
on the edge is a cocycle and no coboundary. -/
theorem coboundary_projectivePlane (k : Fin 2) : projectivePlane.coboundary k = 0 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  rw [FlagSurface.coboundary_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
  obtain ⟨x, rfl⟩ := FlagSurface.cellOf_surjective _ _ b
  obtain ⟨y, rfl⟩ := FlagSurface.cellOf_surjective _ _ c
  have : projectivePlane.incidence k (projectivePlane.cellOf k.castSucc x)
      (projectivePlane.cellOf k.succ y) = 2 := by
    fin_cases k
    exacts [incidence_projectivePlane_zero x y, incidence_projectivePlane_one x y]
  rw [this]
  exact zero_mul _

/-! ### Combinatorial maps

The flags of a combinatorial map are its darts, each seen from the left or from the right. -/

section CombinatorialMap

variable {D V E F : Type*}

/-- **Functions on the vertices of a combinatorial map** have the coboundary of the graph. -/
theorem coboundary_map_zero [Finite D] (M : CombinatorialMapB D V E F) (S : FlagSurface (D × Bool))
    (h₀ : ∀ d, S.switch 0 (d, true) = (M.flip d, false)) (f : V → ZMod 2)
    (g : S.Cell 0 → ZMod 2) (hg : ∀ x, g (S.cellOf 0 x) = f (M.vert x.1)) (d : D) :
    S.coboundary 0 g (S.cellOf 1 (d, true)) = (CombinatorialMap.coboundary (ZMod 2) M f).1 d := by
  rw [coboundary_edge, hg, hg, h₀]
  show f (M.vert d) + f (M.vert (M.flip d)) = f (M.vert (M.flip d)) - f (M.vert d)
  rw [CharTwo.sub_eq_add, add_comm]

/-- **Functions on the edges of a combinatorial map** have at a face the value of the boundary at
this vertex of the dual map. -/
theorem coboundary_map_one [Fintype D] [Fintype E] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (S : FlagSurface (D × Bool))
    (h₀ : ∀ d, S.switch 0 (d, true) = (M.flip d, false))
    (h₁ : ∀ d, S.switch 1 (d, true) = (M.rot d, false)) (z : E → ZMod 2)
    (g : S.Cell 1 → ZMod 2) (hg : ∀ x, g (S.cellOf 1 x) = z (M.edge x.1)) (d : D) :
    S.coboundary 1 g (S.cellOf 2 (d, true)) = M.dual.boundary z (M.face d) := by
  classical
  have h₀' : ∀ e, S.switch 0 (e, false) = (M.flip e, true) := fun e => by
    rw [← S.switch_switch 0 (M.flip e, true), h₀, M.flip_flip]
  have h₁' : ∀ e, S.switch 1 (e, false) = (M.rot⁻¹ e, true) := fun e => by
    rw [← S.switch_switch 1 (M.rot⁻¹ e, true), h₁, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hface : ∀ e, M.face (M.rot⁻¹ (M.flip e)) = M.face e := fun e =>
    (M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
  have hcell : ∀ e e', M.face e = M.face e' → S.cellOf 2 (e, true) = S.cellOf 2 (e', true) := by
    intro e e' h
    obtain ⟨n, rfl⟩ := ((M.face_eq_iff e e').1 h).exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h₁', ← h₀,
        FlagSurface.cellOf_switch (by decide), FlagSurface.cellOf_switch (by decide)]
  let T : Finset (D × Bool) := {x | M.face x.1 = M.face d ∧ x.2 = true}
  have hT : ∀ x, x ∈ T ↔ M.face x.1 = M.face d ∧ x.2 = true := fun x => by simp [T]
  refine (FlagSurface.coboundary_eq_sum (k := 1) (T := T) (fun t ht => ?_) (fun x hx => ?_)
    (fun t ht ht' => ?_) g).trans ?_
  · obtain ⟨e, b⟩ := t
    obtain ⟨h, rfl⟩ := (hT _).1 ht
    exact hcell e d h
  · have : M.face (if x.2 then x.1 else M.flip x.1) = M.face d := by
      refine FlagSurface.eq_of_cellOf_eq (S := S) (k := 2)
        (f := fun x => M.face (if x.2 then x.1 else M.flip x.1)) ?_ hx
      rintro j hj ⟨e, b⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · cases b <;> simp [h₀, h₀', M.flip_flip]
      · cases b
        · have := hface (M.flip e)
          rw [M.flip_flip] at this
          simpa [h₁'] using this
        · have := hface (M.flip (M.rot e))
          rw [M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
          simpa [h₁] using this.symm
    obtain ⟨e, b⟩ := x
    show _ ∨ S.switch 0 _ ∈ _
    cases b
    · exact Or.inr (h₀' e ▸ (hT _).2 ⟨this, rfl⟩)
    · exact Or.inl ((hT _).2 ⟨this, rfl⟩)
  · obtain ⟨e, b⟩ := t
    obtain ⟨-, rfl⟩ := (hT _).1 ht
    have := ((hT _).1 ht').2
    rw [show S.switch (![2, 0] 1) (e, true) = _ from h₀ e] at this
    exact (Bool.false_ne_true this).elim
  · have hsum : ∑ x ∈ T, g (S.cellOf 1 x) = ∑ e with M.face e = M.face d, z (M.edge e) := by
      refine Finset.sum_bij' (fun x _ => x.1) (fun e _ => (e, true)) ?_ ?_ ?_ ?_ ?_
      · exact fun x hx => by simpa using ((hT x).1 hx).1
      · exact fun e he => (hT _).2 ⟨by simpa using he, rfl⟩
      · exact fun x hx => Prod.ext rfl ((hT x).1 hx).2.symm
      · exact fun e _ => rfl
      · exact fun x _ => hg x
    refine hsum.trans ?_
    show _ = ∑ a, M.dual.star (M.face d) a * z a
    rw [← Finset.sum_fiberwise _ M.edge]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const,
      nsmul_eq_mul, Finset.filter_filter]
    rfl

end CombinatorialMap

end Published3.FlagSurfaceCochainSanity
