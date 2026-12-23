/-
One more band between two pieces of a surface is a band closure.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Bands

/-!
# Putting in one band

When the band of one more circle is put into the intermediate surface, the two discs on its rims
become the ladder band, read from the marked vertex backwards on the rim `gA` and forwards on the
rim `gR`.  The plan of the band only depends on the successor and on the marked vertex, so two
surfaces with the same part on the side of `gR` take the band in by one plan.

## Main definitions

* `TuraevViro.Surfaces.bandX`, `bandY`, `bandTurn`: the ladder of the circle of a vertex.

## Main results

* `TuraevViro.Surfaces.exists_bandPlan`: the plan.
* `TuraevViro.Surfaces.IsBanded.walk_rims`: the sides of the discs of an open circle.
* `TuraevViro.Surfaces.IsBanded.exists_isBandClosure`: **one more band is a band closure**.
-/

open PreAbstractSimplicialComplex StringNet Function TuraevViro.Excision

noncomputable section

namespace TuraevViro.Surfaces

variable {n N : ℕ} {J ι : Type}

/-- The rim `gA` of the circle of `a`, backwards from `a`. -/
def bandX (nxt : Equiv.Perm (Fin N)) (a : Fin N) (l : ℕ) : Fin (N + N) :=
  Fin.natAdd N ((⇑nxt.symm)^[l] a)

/-- The rim `gR` of the circle of `a`, forwards from `a`. -/
def bandY (nxt : Equiv.Perm (Fin N)) (a : Fin N) (l : ℕ) : Fin (N + N) :=
  Fin.castAdd N ((⇑nxt)^[l] a)

/-- The diagonals of the ladder of the circle of `a`. -/
def bandTurn (nxt : Equiv.Perm (Fin N)) (a : Fin N) (l : ℕ) : Bool :=
  decide ((⇑nxt.symm)^[l + 1] a < (⇑nxt.symm)^[l] a)

/-- Backwards and forwards by as many steps. -/
theorem iterate_symm_iterate (nxt : Equiv.Perm (Fin N)) (a : Fin N) (l : ℕ) :
    (⇑nxt.symm)^[l] ((⇑nxt)^[l] a) = a ∧ (⇑nxt)^[l] ((⇑nxt.symm)^[l] a) = a :=
  ⟨LeftInverse.iterate nxt.symm_apply_apply l a, LeftInverse.iterate nxt.apply_symm_apply l a⟩

/-- The period of a vertex is that of a successor and of the predecessor. -/
theorem period_spec (nxt : Equiv.Perm (Fin N)) (a : Fin N) :
    0 < minimalPeriod (⇑nxt) a ∧ (⇑nxt)^[minimalPeriod (⇑nxt) a] a = a ∧
      (⇑nxt.symm)^[minimalPeriod (⇑nxt) a] a = a :=
  ⟨minimalPeriod_pos_of_mem_periodicPts (nxt.injective.mem_periodicPts a),
    isPeriodicPt_minimalPeriod _ a,
    (congrArg _ (isPeriodicPt_minimalPeriod (⇑nxt) a).symm).trans
      (iterate_symm_iterate nxt a _).1⟩

/-- A number of steps after which one goes back, as steps forwards. -/
theorem iterate_sub (nxt : Equiv.Perm (Fin N)) (a : Fin N) {i : ℕ}
    (hi : i ≤ minimalPeriod (⇑nxt) a) :
    (⇑nxt)^[minimalPeriod (⇑nxt) a - i] a = (⇑nxt.symm)^[i] a := by
  conv_rhs => rw [← (period_spec nxt a).2.1, ← Nat.add_sub_cancel' hi, iterate_add_apply,
    (iterate_symm_iterate nxt _ i).1]

/-- The period is that of the predecessor. -/
theorem minimalPeriod_symm_le (nxt : Equiv.Perm (Fin N)) (a : Fin N) {l : ℕ} (hl : 0 < l)
    (h : (⇑nxt.symm)^[l] a = a) : minimalPeriod (⇑nxt) a ≤ l :=
  IsPeriodicPt.minimalPeriod_le hl
    ((congrArg _ h.symm).trans (iterate_symm_iterate nxt a l).2 : (⇑nxt)^[l] a = a)

/-- Steps backwards fewer than the period end at different vertices. -/
theorem iterate_symm_injOn (nxt : Equiv.Perm (Fin N)) (a : Fin N) {i j : ℕ}
    (hi : i ≤ minimalPeriod (⇑nxt) a) (hi₀ : 0 < i) (hj : j ≤ minimalPeriod (⇑nxt) a)
    (hj₀ : 0 < j) (h : (⇑nxt.symm)^[i] a = (⇑nxt.symm)^[j] a) : i = j := by
  rw [← iterate_sub nxt a hi, ← iterate_sub nxt a hj] at h
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).1 h
  omega

/-- **The plan of the band** of the circle of a vertex. -/
theorem exists_bandPlan (nxt : Equiv.Perm (Fin N)) (a : Fin N) :
    ∃ (L : List (BandSide (ladderTriangle (p := minimalPeriod (⇑nxt) a) (bandX nxt a)
        (bandY nxt a) (bandTurn nxt a))))
      (Pl : MergePlan (bandWord (ladderTriangle (p := minimalPeriod (⇑nxt) a) (bandX nxt a)
        (bandY nxt a) (bandTurn nxt a))) L),
      L.map (·.1) = (List.range (minimalPeriod (⇑nxt) a)).map
            (fun i => (bandX nxt a i, bandX nxt a (i + 1))) ++
          (bandX nxt a 0, bandY nxt a 0) :: ((List.range (minimalPeriod (⇑nxt) a)).map
            (fun j => (bandY nxt a j, bandY nxt a (j + 1))) ++ [(bandY nxt a 0, bandX nxt a 0)]) ∧
        Pl.faces.Nodup ∧ (∀ j, j ∈ Pl.faces) ∧ Pl.spokes ≠ [] ∧
        ∀ e ∈ Pl.spokes, e.2.1 = e.1.1.swap :=
  exists_ladderPlan _ _ _ (period_spec nxt a).1 (congrArg (Fin.natAdd N) (period_spec nxt a).2.2)
    (congrArg (Fin.castAdd N) (period_spec nxt a).2.1)

/-- The sides of a triangle in a surface closed by discs run round it in the positive order. -/
theorem walk_triangle_isRotated {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (hc : IsCoherent K P) (S : DiscClosure K P v)
    {t : K.OrdTriangle} {a b c : Fin n} (hp : ![a, b, c] ∈ P)
    (ht : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {a, b, c}) :
    (walk S.toMap (S.base.1 (Sum.inl t))).map (·.1) ~r [(a, b), (b, c), (c, a)] := by
  classical
  obtain ⟨hab, -, -, hf⟩ := hc.triangle _ _ _ hp
  let d : K.Dart := ⟨(a, b), hab,
    (K.isRelLowerSet_faces hf).2 (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
  obtain ⟨i, hi⟩ := hc.exists_eq_side (d := d) hp t ht
  have hi₀ := (congrArg Subtype.val hi).symm
  obtain ⟨c₁, hc₁, hn₁, -⟩ := hc.side_spec t i
  rw [hi₀] at hc₁ hn₁
  obtain rfl : c = c₁ := hc.unique _ _ _ _ hp hc₁
  obtain ⟨c₂, hc₂, hn₂, -⟩ := hc.side_spec t (i + 1)
  rw [hn₁] at hc₂ hn₂
  obtain rfl : a = c₂ := hc.unique _ _ _ _ (hc.rotate _ _ _ hp) hc₂
  rw [S.walk_triangle]
  simp only [List.map_cons, List.map_nil]
  have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h3 with rfl | rfl | rfl <;> simp only [Fin.isValue, Fin.reduceAdd] at hn₁ hn₂
  · rw [hi₀, hn₁, hn₂]
  · rw [hi₀, hn₁, hn₂]
    exact ⟨1, rfl⟩
  · rw [hi₀, hn₁, hn₂]
    exact ⟨2, rfl⟩

namespace IsBanded

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt)
include h

/-- With the bands of all circles the intermediate surface is the whole one. -/
theorem bandComplex_univ : bandComplex K K₀ gA gR col Set.univ = K ∧
    bandOrientation K P K₀ gA gR col Set.univ = P := by
  have hf : ∀ s ∈ K.faces, s ∈ (bandComplex K K₀ gA gR col Set.univ).faces := fun s hs =>
    ⟨hs, (h.split s hs).imp_right fun ⟨j, hj⟩ => ⟨j, trivial, hj⟩⟩
  refine ⟨PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => hs.1, hf s⟩),
    Set.ext fun s => ⟨fun hs => hs.1, fun hs => ⟨hs, hf _ ?_⟩⟩⟩
  have hs' : ![s 0, s 1, s 2] ∈ P := by
    convert hs using 1
    funext i
    fin_cases i <;> rfl
  exact (h.coherent.triangle _ _ _ hs').2.2.2

/-- Without bands the intermediate surface is the part. -/
theorem bandComplex_empty : bandComplex K K₀ gA gR col ∅ = K₀ ∧
    ∀ a b c, ![a, b, c] ∈ bandOrientation K P K₀ gA gR col ∅ ↔ ![a, b, c] ∈ P₀ :=
  ⟨PreAbstractSimplicialComplex.ext (Set.ext fun s =>
    ⟨fun hs => hs.2.resolve_right fun ⟨_, hj, _⟩ => hj, fun hs => ⟨h.le s hs, Or.inl hs⟩⟩),
    fun a b c => mem_bandOrientation.trans ((and_congr_right fun _ =>
      ⟨fun hs => hs.2.resolve_right fun ⟨_, hj, _⟩ => hj,
        fun hs => ⟨h.le _ hs, Or.inl hs⟩⟩).trans (h.orientation_iff a b c).symm)⟩

/-- **The sides of the two discs of an open circle** run round the rims from the marked vertex,
backwards on `gA` and forwards on `gR`. -/
theorem walk_rims {S : Set J} {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j)
    {j : J} (hj : j ∉ S)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)) :
    (walk U.toMap (U.base.1 (Sum.inr (Sum.inr (⟨j, hj⟩, true))))).map (·.1) =
        (List.range (minimalPeriod (⇑nxt) (mk j))).map
          (fun l => (gA ((⇑nxt.symm)^[l] (mk j)), gA ((⇑nxt.symm)^[l + 1] (mk j)))) ∧
      (walk U.toMap (U.base.1 (Sum.inr (Sum.inr (⟨j, hj⟩, false))))).map (·.1) =
        (List.range (minimalPeriod (⇑nxt) (mk j))).map
          (fun l => (gR ((⇑nxt)^[l] (mk j)), gR ((⇑nxt)^[l + 1] (mk j)))) := by
  obtain ⟨hp₀, hper, hper'⟩ := period_spec nxt (mk j)
  have hcY : ∀ l, col ((⇑nxt)^[l] (mk j)) = j := fun l =>
    (col_iterate h.col_nxt (mk j) l).trans (hmk j)
  have hcX : ∀ l, col ((⇑nxt.symm)^[l] (mk j)) = j := fun l => by
    rw [← col_iterate h.col_nxt ((⇑nxt.symm)^[l] (mk j)) l, (iterate_symm_iterate nxt _ l).2]
    exact hmk j
  refine ⟨walk_disc_eq (h.isCoherent S) U (Sum.inr (⟨j, hj⟩, true))
      (z := fun l => gA ((⇑nxt.symm)^[l] (mk j))) hp₀ rfl (congrArg gA hper')
      (fun l hl hlp e => ?_) fun l _ => ?_,
    walk_disc_eq (h.isCoherent S) U (Sum.inr (⟨j, hj⟩, false))
      (z := fun l => gR ((⇑nxt)^[l] (mk j))) hp₀ rfl (congrArg gR hper)
      (fun l hl hlp e => not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hlp
        (h.injective_gR e)) fun l _ => ?_⟩
  · have := minimalPeriod_symm_le nxt (mk j) hl (h.injective_gA e)
    omega
  · obtain ⟨d, hd, hd₁⟩ := h.exists_free_prev (S := S) (u := (⇑nxt.symm)^[l + 1] (mk j))
      (by rw [hcX]; exact hj)
    exact ⟨d, hd, by rw [hd₁, iterate_succ_apply', nxt.apply_symm_apply]⟩
  · obtain ⟨d, hd, hd₁⟩ := h.exists_free_next (S := S) (u := (⇑nxt)^[l] (mk j))
      (by rw [hcY]; exact hj)
    exact ⟨d, hd, by rw [hd₁, iterate_succ_apply']⟩

/-- **One more band is a band closure**, with any plan of the ladder of the circle; the vertices
are the same, and the band has the vertices of the ladder. -/
theorem exists_isBandClosure {S : Set J} {v : ι → Fin n} {mk : J → Fin N}
    (hmk : ∀ j, col (mk j) = j) {j₀ : J} (hj₀ : j₀ ∉ S)
    {L : List (BandSide (ladderTriangle (p := minimalPeriod (⇑nxt) (mk j₀))
      (bandX nxt (mk j₀)) (bandY nxt (mk j₀)) (bandTurn nxt (mk j₀))))}
    {Pl : MergePlan (bandWord (ladderTriangle (p := minimalPeriod (⇑nxt) (mk j₀))
      (bandX nxt (mk j₀)) (bandY nxt (mk j₀)) (bandTurn nxt (mk j₀)))) L}
    (hL : L.map (·.1) = (List.range (minimalPeriod (⇑nxt) (mk j₀))).map
          (fun i => (bandX nxt (mk j₀) i, bandX nxt (mk j₀) (i + 1))) ++
        (bandX nxt (mk j₀) 0, bandY nxt (mk j₀) 0) ::
          ((List.range (minimalPeriod (⇑nxt) (mk j₀))).map
            (fun j => (bandY nxt (mk j₀) j, bandY nxt (mk j₀) (j + 1))) ++
            [(bandY nxt (mk j₀) 0, bandX nxt (mk j₀) 0)]))
    (hnd : Pl.faces.Nodup) (hall : ∀ j, j ∈ Pl.faces)
    (hswap : ∀ e ∈ Pl.spokes, e.2.1 = e.1.1.swap)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    {K' : PreAbstractSimplicialComplex (Fin n)} {P' : Set (Fin 3 → Fin n)} {ι' : Type}
    {v' : ι' → Fin n} (hK' : K' = bandComplex K K₀ gA gR col (insert j₀ S))
    (hP' : P' = bandOrientation K P K₀ gA gR col (insert j₀ S))
    (U' : DiscClosure K' P' v') (jD : ι' → ι ⊕ {j : J // j ∉ S} × Bool)
    (hjD : Injective jD) (hv' : ∀ k, v' k = bandMarked v gA gR mk S (jD k))
    (hrange : ∀ x, x ∈ Set.range jD ↔
      x ≠ Sum.inr (⟨j₀, hj₀⟩, true) ∧ x ≠ Sum.inr (⟨j₀, hj₀⟩, false)) :
    ∃ (emb : BandSide (ladderTriangle (p := minimalPeriod (⇑nxt) (mk j₀))
        (bandX nxt (mk j₀)) (bandY nxt (mk j₀)) (bandTurn nxt (mk j₀))) → K'.Dart)
      (tri : Fin (minimalPeriod (⇑nxt) (mk j₀)) ⊕ Fin (minimalPeriod (⇑nxt) (mk j₀)) →
        K'.OrdTriangle) (c : K'.Dart),
      (∀ d, (emb d).1 = ((Fin.addCases gR gA : Fin (N + N) → Fin n) d.1.1,
        (Fin.addCases gR gA : Fin (N + N) → Fin n) d.1.2)) ∧
      c.1 = (gA (mk j₀), gR (mk j₀)) ∧
      (∀ x, ({(tri x).1.1, (tri x).1.2.1, (tri x).1.2.2} : Finset (Fin n)) =
        {(Fin.addCases gR gA : Fin (N + N) → Fin n)
            (ladderTriangle (bandX nxt (mk j₀)) (bandY nxt (mk j₀)) (bandTurn nxt (mk j₀)) x).1,
          (Fin.addCases gR gA : Fin (N + N) → Fin n)
            (ladderTriangle (bandX nxt (mk j₀)) (bandY nxt (mk j₀)) (bandTurn nxt (mk j₀)) x).2.1,
          (Fin.addCases gR gA : Fin (N + N) → Fin n)
            (ladderTriangle (bandX nxt (mk j₀)) (bandY nxt (mk j₀))
              (bandTurn nxt (mk j₀)) x).2.2}) ∧
      IsBandClosure Pl U U' (Sum.inr (⟨j₀, hj₀⟩, true)) (Sum.inr (⟨j₀, hj₀⟩, false)) id jD emb tri
        c := by
  classical
  subst hK' hP'
  have hrims := h.walk_rims hmk hj₀ U
  have hma := hmk j₀
  generalize ha : mk j₀ = a at *
  set p := minimalPeriod (⇑nxt) a
  set g : Fin (N + N) → Fin n := Fin.addCases gR gA with hg
  have hgX : ∀ l, g (bandX nxt a l) = gA ((⇑nxt.symm)^[l] a) := fun l => Fin.addCases_right _
  have hgY : ∀ l, g (bandY nxt a l) = gR ((⇑nxt)^[l] a) := fun l => Fin.addCases_left _
  obtain ⟨hp₀, hper, hper'⟩ := period_spec nxt a
  have hcY : ∀ l, col ((⇑nxt)^[l] a) = j₀ := fun l => (col_iterate h.col_nxt a l).trans hma
  have hcX : ∀ l, col ((⇑nxt.symm)^[l] a) = j₀ := fun l => by
    rw [← col_iterate h.col_nxt ((⇑nxt.symm)^[l] a) l, (iterate_symm_iterate nxt a l).2]
    exact hma
  have hstep : ∀ l, nxt ((⇑nxt.symm)^[l + 1] a) = (⇑nxt.symm)^[l] a := fun l => by
    rw [iterate_succ_apply', nxt.apply_symm_apply]
  -- a square of the circle, read on the ladder
  let w : Fin p → Fin N := fun i => (⇑nxt.symm)^[i.1 + 1] a
  have hτ : ∀ x, ![g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).1,
      g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).2.1,
      g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).2.2] =
      Sum.elim (fun i : Fin p => ![gR (max (w i) (nxt (w i))), gA (nxt (w i)), gA (w i)])
        (fun i : Fin p => ![gR (w i), gR (nxt (w i)), gA (min (w i) (nxt (w i)))]) x := by
    rintro (i | i) <;>
      have hY₀ : (⇑nxt)^[p - i.1] a = (⇑nxt.symm)^[i.1] a := iterate_sub nxt a i.2.le <;>
      have hY₁ : (⇑nxt)^[p - (i.1 + 1)] a = (⇑nxt.symm)^[i.1 + 1] a := iterate_sub nxt a i.2 <;>
      have hχ : bandTurn nxt a i.1 = decide (w i < nxt (w i)) := by
        show decide _ = decide _
        rw [hstep]
    · simp only [ladderTriangle, Sum.elim_inl, hχ, hgX]
      by_cases hlt : w i < nxt (w i)
      · rw [decide_eq_true hlt, cond_true, hgY, hY₀, max_eq_right hlt.le]
        simp only [w, hstep]
      · rw [decide_eq_false hlt, cond_false, hgY, hY₁, max_eq_left (not_lt.1 hlt)]
        simp only [w, hstep]
    · simp only [ladderTriangle, Sum.elim_inr, hχ, hgY, hY₀, hY₁]
      by_cases hlt : w i < nxt (w i)
      · rw [decide_eq_true hlt, cond_true, hgX, min_eq_left hlt.le]
        simp only [w, hstep]
      · rw [decide_eq_false hlt, cond_false, hgX, min_eq_right (not_lt.1 hlt)]
        simp only [w, hstep]
  have hfull : ∀ s ∈ K.faces, ∀ x ∈ s, IsOnRim gA gR col j₀ x →
      s ∈ (bandComplex K K₀ gA gR col (insert j₀ S)).faces := fun s hs x hxs hx =>
    h.mem_of_isOnRim (Set.mem_insert _ _) hx hs hxs
  have hband : ∀ x : Fin p ⊕ Fin p,
      let τ := ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x
      ![g τ.1, g τ.2.1, g τ.2.2] ∈ bandOrientation K P K₀ gA gR col (insert j₀ S) ∧
        ({g τ.1, g τ.2.1, g τ.2.2} : Finset (Fin n)) ∉ (bandComplex K K₀ gA gR col S).faces := by
    intro x τ
    have hmem : ![g τ.1, g τ.2.1, g τ.2.2] ∈ P ∧
        (∃ u, gA u ∈ ({g τ.1, g τ.2.1, g τ.2.2} : Finset _)) ∧
        ∃ u, col u = j₀ ∧ gR u ∈ ({g τ.1, g τ.2.1, g τ.2.2} : Finset _) := by
      have e := hτ x
      have e₀ := congrFun e 0
      have e₁ := congrFun e 1
      have e₂ := congrFun e 2
      rcases x with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at e e₀ e₁ e₂ ⊢ <;>
        rw [e] <;> refine ⟨?_, ?_, ?_⟩
      · exact h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ (h.square_positive (w i)).2)
      · exact ⟨w i, by simp [show g τ.2.2 = gA (w i) from e₂]⟩
      · refine ⟨max (w i) (nxt (w i)), ?_,
          by simp [show g τ.1 = gR (max (w i) (nxt (w i))) from e₀]⟩
        rcases max_choice (w i) (nxt (w i)) with e' | e' <;> rw [e']
        exacts [hcX _, (h.col_nxt _).trans (hcX _)]
      · exact (h.square_positive (w i)).1
      · exact ⟨min (w i) (nxt (w i)), by simp [show g τ.2.2 = gA (min (w i) (nxt (w i))) from e₂]⟩
      · exact ⟨w i, hcX _, by simp [show g τ.1 = gR (w i) from e₀]⟩
    obtain ⟨hP, ⟨u, hu⟩, u', hcol, hu'⟩ := hmem
    refine ⟨mem_bandOrientation.2 ⟨hP, hfull _ (h.coherent.triangle _ _ _ hP).2.2.2 _ hu'
      ⟨u', hcol, Or.inr rfl⟩⟩, fun hs => ?_⟩
    rcases hs.2 with hs₀ | ⟨i, hi, hall⟩
    · exact h.apart _ hs₀ _ _ hu hu'
    · exact hj₀ (h.isOnRim_unique ⟨u', hcol, Or.inr rfl⟩ (hall _ hu') ▸ hi)
  have hcoh' := h.isCoherent (insert j₀ S)
  have htri : ∀ x : Fin p ⊕ Fin p, ∃ t : (bandComplex K K₀ gA gR col (insert j₀ S)).OrdTriangle,
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) =
        {g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).2.1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) x).2.2} := fun x => by
    exact hcoh'.exists_ordTriangle (hband x).1
  choose tri htri using htri
  -- the intermediate surface inside the next one
  have himg : ∀ s ∈ (bandComplex K K₀ gA gR col S).faces,
      s.image id ∈ (bandComplex K K₀ gA gR col (insert j₀ S)).faces := fun s hs => by
    rw [Finset.image_id]
    exact ⟨hs.1, hs.2.imp_right fun ⟨i, hi, hall⟩ => ⟨i, Set.mem_insert_of_mem _ hi, hall⟩⟩
  have hsame : ∀ {x : Fin n}, ¬ IsOnRim gA gR col j₀ x → ∀ s, x ∈ s →
      (s ∈ (bandComplex K K₀ gA gR col S).faces ↔
        s ∈ (bandComplex K K₀ gA gR col (insert j₀ S)).faces) := by
    refine fun {x} hx s hxs => ⟨fun hs => Finset.image_id (s := s) ▸ himg s hs,
      fun hs => ⟨hs.1, hs.2.imp_right ?_⟩⟩
    rintro ⟨i, hi | hi, hr⟩
    exacts [absurd (hi ▸ hr x hxs) hx, ⟨i, hi, hr⟩]
  have hstar : ∀ {x : Fin n}, ¬ IsOnRim gA gR col j₀ x →
      IsStarMap (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
        (bandComplex K K₀ gA gR col (insert j₀ S))
        (bandOrientation K P K₀ gA gR col (insert j₀ S)) id x := fun {x} hx => {
    injective := injective_id
    mem := fun s hs hxs => by rw [Finset.image_id]; exact (hsame hx s hxs).2 hs
    exists_mem := fun s hs hxs => ⟨s, (hsame hx s hxs).1 hs, Finset.image_id⟩
    orientation := fun b c e hxe => and_congr_right fun _ =>
      hsame hx _ (by rcases hxe with rfl | rfl | rfl <;> simp) }
  have hoff : ∀ {d : (bandComplex K K₀ gA gR col (insert j₀ S)).Dart},
      IsFree (bandOrientation K P K₀ gA gR col (insert j₀ S)) d →
        ¬ IsOnRim gA gR col j₀ d.1.1 := fun {d} hd ⟨u, hu, hu'⟩ =>
    h.notMem_of_free hd hu' (hu ▸ Set.mem_insert _ _)
  have hT' : IsTriangleOrder _ _ :=
    ⟨hcoh'.rotate, hcoh'.triangle, hcoh'.positive, hcoh'.asymm⟩
  have hdiscs : ∀ k, (walk U'.toMap (U'.base.1 (Sum.inr k))).map (·.1) =
      (walk U.toMap (U.base.1 (Sum.inr (jD k)))).map fun d => (id d.1.1, id d.1.2) := by
    intro k
    let f := ⇑(U'.rot⁻¹ * Dart.flip (bandComplex K K₀ gA gR col (insert j₀ S)))
    let q := minimalPeriod f (U'.discBase k)
    have hface : ∀ l, U'.face (f^[l] (U'.discBase k)) = Sum.inr k := fun l => by
      induction l with
      | zero => exact U'.face_discBase k
      | succ l ih => rw [iterate_succ_apply']; exact (face_next U' _).trans ih
    have hz : ∀ l, (f^[l] (U'.discBase k)).1.2 = (f^[l + 1] (U'.discBase k)).1.1 := fun l => by
      rw [iterate_succ_apply']
      exact (fst_next U' _).symm
    have hq : f^[q] (U'.discBase k) = U'.discBase k := isPeriodicPt_minimalPeriod f _
    refine Eq.trans ?_ (walk_disc_eq (h.isCoherent S) U (jD k)
      (z := fun l => (f^[l] (U'.discBase k)).1.1) (p := q) ?_ ?_ ?_ ?_ ?_).symm
    · have hw : walk U'.toMap (U'.base.1 (Sum.inr k)) = List.iterate f (U'.discBase k) q := rfl
      rw [hw]
      refine List.ext_getElem (by simp) fun l hl _ => ?_
      simp only [List.getElem_map, List.getElem_iterate, List.getElem_range]
      exact Prod.ext rfl (hz l)
    · exact minimalPeriod_pos_of_mem_periodicPts
        ((Equiv.injective _).mem_periodicPts _)
    · exact (U'.vert_discBase k).trans (hv' k)
    · rw [hq]
      rfl
    · intro l hl hlq hcon
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hlq
        (U'.disc_vertex_inj _ _ k k (hface l) (U'.face_discBase k) hcon)
    · intro l _
      have hfree : IsFree (bandOrientation K P K₀ gA gR col (insert j₀ S))
          (f^[l] (U'.discBase k)) := (isFree_iff hT' U' _).2 ⟨k, hface l⟩
      set d := f^[l] (U'.discBase k) with hd
      have hmem : ({d.1.1, d.1.2} : Finset (Fin n)) ∈ (bandComplex K K₀ gA gR col S).faces :=
        (hsame (hoff hfree) _ (by simp)).2 d.2.2
      refine ⟨⟨d.1, d.2.1, hmem⟩, ((hstar (hoff hfree)).isFree_iff (fun _ _ _ hp => hp.2)
        (d := ⟨d.1, d.2.1, hmem⟩) (d₂ := d) rfl (Or.inl rfl)).2 hfree, Prod.ext rfl ?_⟩
      exact hz l
  refine (isBandClosure_of_triangles
    (τ := ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a))
    (x := bandX nxt a) (y := bandY nxt a) hL hnd hall hswap (U := U) (T := U')
    (a := Sum.inr (⟨j₀, hj₀⟩, true)) (b := Sum.inr (⟨j₀, hj₀⟩, false)) (i := id) (jD := jD)
    strictMono_id himg (fun t => ?_) (by simp) hjD
    (fun x hxa hxb => (hrange x).2 ⟨hxa, hxb⟩) (fun k => (hrange (jD k)).1 ⟨k, rfl⟩) hdiscs
    h.strictMono (tri := tri) (fun x => walk_triangle_isRotated hcoh' U' (hband x).1 (htri x))
    ?_ ?_ ?_ ?_ ?_ ?_).elim fun emb hc₀ => hc₀.elim fun c ⟨hemb, hc, hclose⟩ =>
      ⟨emb, tri, c, hemb, hc.trans (Prod.ext (hgX 0) (hgY 0)), htri, hclose⟩
  · exact ⟨fun hs => ⟨hs.1, t.2.2.2⟩, fun hs => ⟨hs.1, Finset.image_id
      (s := ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n))) ▸ himg _ t.2.2.2⟩⟩
  · intro x x' he
    have hs := (htri x).symm.trans ((congrArg (fun t : OrdTriangle _ =>
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n))) he).trans (htri x'))
    have hset : ∀ y : Fin p ⊕ Fin p, ∀ u, gA u ∈
        ({g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) y).1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) y).2.1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) y).2.2} : Finset (Fin n)) ↔
        Sum.elim (fun i => u = nxt (w i) ∨ u = w i) (fun i => u = min (w i) (nxt (w i))) y := by
      intro y u
      have e₀ := congrFun (hτ y) 0
      have e₁ := congrFun (hτ y) 1
      have e₂ := congrFun (hτ y) 2
      rcases y with i | i <;> simp at e₀ e₁ e₂ ⊢ <;>
        simp [e₀, e₁, e₂, h.injective_gA.eq_iff, (h.lt _ _).ne']
    have hsetR : ∀ i : Fin p, ∀ u, gR u ∈
        ({g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) (Sum.inr i)).1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) (Sum.inr i)).2.1,
          g (ladderTriangle (bandX nxt a) (bandY nxt a) (bandTurn nxt a) (Sum.inr i)).2.2} :
            Finset (Fin n)) ↔ u = w i ∨ u = nxt (w i) := by
      intro i u
      have e₀ := congrFun (hτ (Sum.inr i)) 0
      have e₁ := congrFun (hτ (Sum.inr i)) 1
      have e₂ := congrFun (hτ (Sum.inr i)) 2
      simp at e₀ e₁ e₂ ⊢
      simp [e₀, e₁, e₂, h.injective_gR.eq_iff, (h.lt _ _).ne]
    have hinj : ∀ i i' : Fin p, (∀ u, (u = w i ∨ u = nxt (w i)) ↔ (u = w i' ∨ u = nxt (w i'))) →
        i = i' := fun i i' hii => by
      have hw : w i = w i' := by
        rcases (hii (w i)).1 (Or.inl rfl) with e | e
        · exact e
        rcases (hii (nxt (w i))).1 (Or.inr rfl) with e' | e'
        · exact absurd (show nxt (nxt (w i')) = w i' by rw [← e, e']) (h.nxt_nxt_ne _)
        · exact absurd (e'.trans e.symm) (h.nxt_ne _)
      exact Fin.ext (by
        have := iterate_symm_injOn nxt a i.2 i.1.succ_pos i'.2 i'.1.succ_pos hw
        omega)
    rcases x with i | i <;> rcases x' with i' | i'
    · exact congrArg Sum.inl (hinj i i' fun u => by
        have := (hset (Sum.inl i) u).symm.trans (hs ▸ hset (Sum.inl i') u)
        simpa [or_comm] using this)
    · have h₁ := (hset (Sum.inr i') _).1 (hs ▸ (hset (Sum.inl i) (nxt (w i))).2 (Or.inl rfl))
      have h₂ := (hset (Sum.inr i') _).1 (hs ▸ (hset (Sum.inl i) (w i)).2 (Or.inr rfl))
      exact absurd (h₁.trans h₂.symm) (h.nxt_ne _)
    · have h₁ := (hset (Sum.inr i) _).1 (hs.symm ▸ (hset (Sum.inl i') (nxt (w i'))).2 (Or.inl rfl))
      have h₂ := (hset (Sum.inr i) _).1 (hs.symm ▸ (hset (Sum.inl i') (w i')).2 (Or.inr rfl))
      exact absurd (h₁.trans h₂.symm) (h.nxt_ne _)
    · exact congrArg Sum.inr (hinj i i' fun u => (hsetR i u).symm.trans (hs ▸ hsetR i' u))
  · intro t
    by_cases ht : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) ∈
        (bandComplex K K₀ gA gR col S).faces
    · exact Or.inl ⟨⟨t.1, t.2.1, t.2.2.1, ht⟩, rfl⟩
    right
    have hall : ∀ x ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)),
        IsOnRim gA gR col j₀ x := fun x hx => by
      by_contra hno
      exact ht ((hsame hno _ hx).2 t.2.2.2)
    have ht₀ : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) ∉ K₀.faces := fun hs =>
      ht ⟨h.le _ hs, Or.inl hs⟩
    obtain ⟨u, hu⟩ := h.square_cases _ _ _ t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne
      t.2.2.2.1 ht₀
    have hcol : col u = j₀ := by
      rcases hu with hu | hu
      · obtain ⟨u', hu', e⟩ := hall (gR u) (hu ▸ by simp)
        exact h.isOnRim_unique ⟨u, rfl, Or.inr rfl⟩ ⟨u', hu', e⟩
      · obtain ⟨u', hu', e⟩ := hall (gA u) (hu ▸ by simp)
        exact h.isOnRim_unique ⟨u, rfl, Or.inl rfl⟩ ⟨u', hu', e⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin p, w i = u := by
      obtain ⟨l, hl⟩ := h.connected (nxt u) a
        ((h.col_nxt u).trans (hcol.trans hma.symm))
      have hnu : nxt u = (⇑nxt.symm)^[l % p] a := by
        have hp' : IsPeriodicPt (⇑nxt.symm) p a := hper'
        rw [hp'.iterate_mod_apply, ← hl, (iterate_symm_iterate nxt _ l).1]
      exact ⟨⟨l % p, Nat.mod_lt _ hp₀⟩, by
        show (⇑nxt.symm)^[l % p + 1] a = u
        rw [iterate_succ_apply', ← hnu, nxt.symm_apply_apply]⟩
    subst hi
    have hperm : ∀ b c e : Fin n, ({b, c, e} : Finset (Fin n)) = {c, e, b} := fun b c e => by
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases hu with hu | hu
    · refine ⟨Sum.inr i, IsCoherent.ordTriangle_ext ((htri _).trans ?_)⟩
      rw [hu]
      have e₀ := congrFun (hτ (Sum.inr i)) 0
      have e₁ := congrFun (hτ (Sum.inr i)) 1
      have e₂ := congrFun (hτ (Sum.inr i)) 2
      simp at e₀ e₁ e₂
      rw [e₀, e₁, e₂]
    · refine ⟨Sum.inl i, IsCoherent.ordTriangle_ext ((htri _).trans ?_)⟩
      rw [hu]
      have e₀ := congrFun (hτ (Sum.inl i)) 0
      have e₁ := congrFun (hτ (Sum.inl i)) 1
      have e₂ := congrFun (hτ (Sum.inl i)) 2
      simp at e₀ e₁ e₂
      rw [e₀, e₁, e₂, hperm]
  · intro t₀ x e
    refine (hband x).2 ?_
    rw [← htri x, ← e]
    exact t₀.2.2.2
  · exact hrims.1.trans (List.map_congr_left fun l _ => Prod.ext (hgX l).symm (hgX (l + 1)).symm)
  · exact hrims.2.trans (List.map_congr_left fun l _ => Prod.ext (hgY l).symm (hgY (l + 1)).symm)
  · exact (hgY 0).trans_lt ((h.lt _ _).trans_eq (hgX 0).symm)

end IsBanded

end TuraevViro.Surfaces
