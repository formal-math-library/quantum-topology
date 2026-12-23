import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Published3.PolyhedralGluing.TwoSided

/-!
# Tests for two-sided surfaces

* The surface is made of glued faces.
* An even number of its faces meets at an edge inside of the manifold. If there are two of them,
  they divide the polyhedra at the edge into those of the two sides.
* At the edges of the surface the sides are given by the sides of its faces.
* Surfaces that separate the manifold are two-sided.
* The disc in which two balls meet is two-sided, the projective plane in projective space is not.
-/

namespace Published3.PolyhedralGluing.TwoSidedSanity

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- The surface is made of glued faces, and contains with every face the one to which it is glued.
-/
theorem glue_mem (S : G.TwoSidedSurface) {d : D} (hd : d ∈ S.faces) :
    G.glue d ≠ d ∧ G.glue d ∈ S.faces := by
  have h := (S.side_glue d).2 hd
  refine ⟨fun e => h (congrArg S.side e), (S.side_glue _).1 ?_⟩
  rw [G.glue_glue]
  exact h.symm

open Classical in
/-- The number of the faces of the surface that one crosses on the way around an edge is even. -/
theorem even_card (S : G.TwoSidedSurface) {d : D} {n : ℕ} (h : (G.glue * G.flip)^[n] d = d) :
    Even ((Finset.range n).filter fun i => G.flip ((G.glue * G.flip)^[i] d) ∈ S.faces).card := by
  suffices S.side ((G.glue * G.flip)^[n] d) = S.side d ↔
      Even ((Finset.range n).filter fun i => G.flip ((G.glue * G.flip)^[i] d) ∈ S.faces).card from
    this.1 (congrArg S.side h)
  clear h
  induction n with
  | zero => exact iff_of_true rfl Even.zero
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.range_add_one, Finset.filter_insert]
    generalize (G.glue * G.flip)^[n] d = e at *
    have h := S.side_glue (G.flip e)
    rw [S.side_flip] at h
    by_cases he : G.flip e ∈ S.faces
    · rw [if_pos he, Finset.card_insert_of_notMem fun h =>
        Finset.notMem_range_self (Finset.mem_filter.1 h).1, Nat.even_add_one, ← ih]
      replace h := h.2 he
      change S.side (G.glue (G.flip e)) = _ ↔ _
      revert h
      generalize S.side (G.glue (G.flip e)) = a
      generalize S.side e = b
      generalize S.side d = c
      revert a b c
      decide
    · rw [if_neg he, ← ih]
      have h := not_not.1 (mt h.1 he)
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- From one face of the surface at an edge up to the next one the polyhedra lie on one side. -/
private theorem exists_interval (S : G.TwoSidedSurface) {a b : D}
    (h : (G.glue * G.flip).SameCycle a b)
    (hS : ∀ e, (G.glue * G.flip).SameCycle a e → (G.flip e ∈ S.faces ↔ e = a ∨ e = b)) :
    ∃ m, ((G.glue * G.flip) ^ m) a = b ∧
      ∀ i, 0 < i → i ≤ m → S.side (((G.glue * G.flip) ^ i) a) = !S.side a := by
  classical
  set w := G.glue * G.flip
  have hex : ∃ m, (w ^ m) a = b := h.exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi him => ?_⟩
  have step (e : D) : S.side (w e) ≠ S.side e ↔ G.flip e ∈ S.faces := by
    rw [← S.side_glue, S.side_flip]
    rfl
  induction i, hi using Nat.le_induction with
  | base => exact Bool.eq_not.2 ((step a).2 ((hS a (.refl _ _)).2 (Or.inl rfl)))
  | succ i hi ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
    refine not_not.1 (mt (step _).1 fun he => ?_)
    obtain he | he := (hS _ ⟨i, by simp⟩).1 he
    · refine Nat.find_min hex (m := Nat.find hex - i) (by omega) ?_
      have := Nat.find_spec hex
      rwa [← Nat.sub_add_cancel (show i ≤ Nat.find hex by omega), pow_add, Equiv.Perm.mul_apply,
        he] at this
    · exact Nat.find_min hex (by omega) he

/-- **The two sides at an edge.** If exactly two faces of the surface meet at an edge, then the
polyhedra from the first face to the second are on one side, and those from the second face to the
first on the other. -/
theorem exists_intervals (S : G.TwoSidedSurface) {a b : D} (hab : a ≠ b)
    (h : (G.glue * G.flip).SameCycle a b)
    (hS : ∀ e, (G.glue * G.flip).SameCycle a e → (G.flip e ∈ S.faces ↔ e = a ∨ e = b)) :
    ∃ m n, ((G.glue * G.flip) ^ m) a = b ∧ ((G.glue * G.flip) ^ n) b = a ∧
      (∀ i, 0 < i → i ≤ m → S.side (((G.glue * G.flip) ^ i) a) = !S.side a) ∧
        ∀ i, 0 < i → i ≤ n → S.side (((G.glue * G.flip) ^ i) b) = S.side a := by
  obtain ⟨m, hm, h₁⟩ := exists_interval S h hS
  obtain ⟨n, hn, h₂⟩ := exists_interval S h.symm fun e he =>
    (hS e (h.trans he)).trans or_comm
  have hb : S.side b = !S.side a := by
    rw [← hm]
    exact h₁ m (Nat.pos_of_ne_zero fun h0 => hab (by rw [← hm, h0]; rfl)) le_rfl
  exact ⟨m, n, hm, hn, h₁, fun i hi hin => by rw [h₂ i hi hin, hb, Bool.not_not]⟩

/-- At every edge of the surface the sides are given by the sides of its faces. -/
theorem side_eq_side {S T : G.TwoSidedSurface} (h : S.faces = T.faces)
    (hs : ∀ d ∈ S.faces, S.side d = T.side d) {d : D} {s : Equiv.Perm D}
    (hmem : s ∈ Subgroup.closure {G.flip, G.glue}) (hd : s d ∈ S.faces) : S.side d = T.side d := by
  have key : ∀ d, S.side (s d) = T.side (s d) ↔ S.side d = T.side d := by
    clear hd
    induction hmem using Subgroup.closure_induction with
    | mem f hf =>
      intro d
      obtain rfl | rfl := hf
      · rw [S.side_flip, T.side_flip]
      · have h₁ := S.side_glue d
        rw [h, ← T.side_glue] at h₁
        revert h₁
        generalize S.side (G.glue d) = a
        generalize S.side d = b
        generalize T.side (G.glue d) = a'
        generalize T.side d = b'
        revert a b a' b'
        decide
    | one => exact fun d => Iff.rfl
    | mul f g _ _ hf hg => exact fun d => (hf (g d)).trans (hg d)
    | inv f _ hf =>
      intro d
      have h₁ := hf (f⁻¹ d)
      rw [show f (f⁻¹ d) = d from f.apply_symm_apply d] at h₁
      exact h₁.symm
  exact (key d).1 (hs _ hd)

/-- **Surfaces that separate.** If the polyhedra are divided into two sets, then the faces in which
polyhedra of the two sets meet form a two-sided surface, with one set on its positive side. -/
theorem exists_of_polyhedra (c : D → Bool) (hn : ∀ d, c (G.next d) = c d)
    (hf : ∀ d, c (G.flip d) = c d) :
    ∃ S : G.TwoSidedSurface, S.side = c ∧ S.faces = {d | c (G.glue d) ≠ c d} := by
  refine ⟨⟨{d | c (G.glue d) ≠ c d}, c, hf, fun _ => Iff.rfl, fun {d} hd => ?_, fun _ => hn _⟩,
    rfl, rfl⟩
  have h := G.next_glue_next d fun e => hd (congrArg c e)
  rwa [Set.mem_ofPred_eq, hn, ← hn (G.glue (G.next d)), h]

/-- Example. The disc in which two balls meet is two-sided, with one ball on its positive side. -/
theorem exists_twoBalls : ∃ S : twoBalls.TwoSidedSurface, S.faces = {d | d.1 = true} := by
  obtain ⟨S, -, h⟩ := exists_of_polyhedra (G := twoBalls) Prod.snd (fun _ => rfl) (by decide)
  refine ⟨S, h.trans ?_⟩
  ext d
  revert d
  decide

/-- Example. Two hemispheres of a ball, glued by the antipodal map, make a projective plane in
projective space. It is not two-sided. -/
theorem faces_ne_univ (S : (lens 2 1).TwoSidedSurface) : S.faces ≠ Set.univ := fun h => by
  have h₁ := (S.side_glue (0, true)).2 (h ▸ trivial)
  have h₂ := S.side_next (d := (0, true)) (h ▸ trivial)
  have h₃ := S.side_flip (1, true)
  exact h₁ (h₃.trans h₂)

end Published3.PolyhedralGluing.TwoSidedSanity
