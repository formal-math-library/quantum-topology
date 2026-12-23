import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Laws

/-!
# One slice in a state of beads

The value of a word that starts with a crossing, a minimum or a maximum at a given place, with any
fresh names for new points, and the linearity of the value in legs put on points.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace BeadState

variable {L : NamedLine} {st st' st'' : BeadState k H}

lemma AgreesOn.refl : AgreesOn L st st := Agrees.refl st

lemma AgreesOn.trans (h : AgreesOn L st st') (h' : AgreesOn L st' st'') : AgreesOn L st st'' := by
  rw [agreesOn_iff] at h h' ⊢
  exact ⟨h'.1.trans h.1, fun p hp => (h'.2.1 p hp).trans (h.2.1 p hp),
    fun p hp e => (h'.2.2 p hp e).trans (h.2.2 p hp e)⟩

lemma AgreesOn.symm (h : AgreesOn L st st') : AgreesOn L st' st := by
  rw [agreesOn_iff] at h ⊢
  exact ⟨h.1.symm, fun p hp => (h.2.1 p hp).symm, fun p hp e => (h.2.2 p hp e).symm⟩

lemma AgreesOn.of_eq (h : st = st') : AgreesOn L st st' := h ▸ AgreesOn.refl

lemma AgreesOn.of_perm {M : NamedLine} (h : AgreesOn L st st') (e : L.Perm M) :
    AgreesOn M st st' := by
  rw [agreesOn_iff] at h ⊢
  exact ⟨h.1, fun p hp => h.2.1 p (e.mem_iff.2 hp), fun p hp => h.2.2 p (e.mem_iff.2 hp)⟩

lemma AgreesOn.put (h : AgreesOn L st st') (hw : IsWellFormed L st) {p : ℕ × Bool} (hp : p ∈ L)
    (c : H) : AgreesOn L (st.put p c) (st'.put p c) :=
  Agrees.bead h hw hp _

lemma put_false (y : ℕ) (c : H) : st.put (y, false) c = st.bead (y, false) c := rfl

lemma put_true (x : ℕ) (c : H) :
    st.put (x, true) c = st.bead (x, true) (HopfAlgebra.antipode k c) := rfl

end BeadState

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ : Type u}

/-- The states at a crossing as legs put on the lower and on the upper strand. -/
lemma crossState_eq_put (o : Bool) (x y : ℕ × Bool) (e : H × H) (st : BeadState k H) :
    crossState o x y e st =
      if o then (st.put x e.2).put y e.1 else (st.put y e.2).put x e.1 := rfl

lemma BeadState.Agrees.cupState {ρ : ℕ → ℕ} {A B A' B' : NamedLine} {st st' : BeadState k H}
    (h : Agrees ρ (A ++ B) (A' ++ B') st st') (hA : A.length = A'.length)
    (hw : IsWellFormed (A ++ B) st) (up : Bool) {p q p' q' : ℕ}
    (hp : p ∉ (A ++ B).map Prod.fst) (hq : q ∉ (A ++ B).map Prod.fst) (hpq : p ≠ q)
    (hp' : p' ∉ (A' ++ B').map Prod.fst) (hq' : q' ∉ (A' ++ B').map Prod.fst) (hpq' : p' ≠ q') :
    Agrees (update (update ρ p p') q q') (A ++ (p, up) :: (q, !up) :: B)
      (A' ++ (p', up) :: (q', !up) :: B') (cupState hv up p q st) (cupState hv up p' q' st') := by
  obtain ⟨hA', hB'⟩ := List.append_inj (h.line.trans List.map_append) (by simpa using hA.symm)
  have hne : ∀ z ∈ A ++ B, z.1 ≠ p ∧ z.1 ≠ q := fun z hz =>
    ⟨fun e => hp (e ▸ fst_mem (b := z.2) hz), fun e => hq (e ▸ fst_mem (b := z.2) hz)⟩
  have hline : A' ++ (p', up) :: (q', !up) :: B' = (A ++ (p, up) :: (q, !up) :: B).map
      fun z => (update (update ρ p p') q q' z.1, z.2) := by
    rw [hA', hB']
    simp only [List.map_append, List.map_cons, Function.update_self,
      Function.update_of_ne hpq]
    refine congrArg₂ _ (List.map_congr_left fun z hz => ?_)
      (congrArg (fun M => (p', up) :: (q', !up) :: M) (List.map_congr_left fun z hz => ?_)) <;>
      rw [Function.update_of_ne (hne z (by simp [hz])).2,
        Function.update_of_ne (hne z (by simp [hz])).1]
  have hperm : ∀ a b : ℕ × Bool, (a :: b :: (A ++ B)).Perm (A ++ a :: b :: B) := fun a b =>
    (List.perm_middle.trans (List.perm_middle.cons _)).symm
  have hcomm : update (update ρ q q') p p' = update (update ρ p p') q q' :=
    (Function.update_comm hpq _ _ _).symm
  cases up
  · have key := (h.cup hw hq hp hpq.symm hq' hp' hpq'.symm (cupValue hv false)).of_perm
      ((List.Perm.swap _ _ _).trans (hperm (p, false) (q, true)))
    rw [hcomm] at key
    rw [hline]
    exact key
  · have key := (h.cup hw hp hq hpq hp' hq' hpq' (cupValue hv true)).of_perm
      (hperm (p, true) (q, false))
    rw [hline]
    exact key

/-- The value of a word that starts with a crossing at the place after `A`. -/
lemma value_crossing {l r : List (TangleEnd κ)} (a b : TangleEnd κ) (o : Bool)
    (w : List (Slice κ (NoCoupon κ))) {A B : NamedLine} (hA : A.length = l.length)
    (x y : ℕ × Bool) (st : BeadState k H) :
    value hv μ (⟨l, .crossing a b o, r⟩ :: w) (A ++ x :: y :: B) st =
      ∑ e ∈ crossingLegs hv o,
        value hv μ w (A ++ y :: x :: B) (crossState o x y e st) := by
  simp [value, ← hA]

/-- The value of a word that starts with a maximum at the place after `A`. -/
lemma value_cap {l r : List (TangleEnd κ)} (a : TangleEnd κ) (w : List (Slice κ (NoCoupon κ)))
    {A B : NamedLine} (hA : A.length = l.length) {x y : ℕ × Bool} (hxy : y.2 = !x.2)
    (st : BeadState k H) :
    value hv μ (⟨l, .cap a, r⟩ :: w) (A ++ x :: y :: B) st =
      value hv μ w (A ++ B) (capState hv μ x y st) := by
  simp [value, ← hA, hxy]

/-- The value of a word that starts with a minimum, with any fresh names. -/
lemma value_cup {l r : List (TangleEnd κ)} (a : TangleEnd κ) (w : List (Slice κ (NoCoupon κ)))
    {A B : NamedLine} (hA : A.length = l.length) {st : BeadState k H}
    (hw : IsWellFormed (A ++ B) st) {p q : ℕ} (hp : p ∉ (A ++ B).map Prod.fst)
    (hq : q ∉ (A ++ B).map Prod.fst) (hpq : p ≠ q) :
    value hv μ (⟨l, .cup a, r⟩ :: w) (A ++ B) st =
      value hv μ w (A ++ (p, a.2) :: (q, !a.2) :: B) (cupState hv a.2 p q st) := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ B)
  have h := (Agrees.refl (L := A ++ B) st).cupState hv rfl hw a.2 hp hq hpq n₁ n₂ (by omega)
  simp only [value, List.take_left' hA, List.drop_left' hA]
  exact value_congr hv μ w (hw.cupState hv hp hq hpq a.2) h

lemma value_eq_of_agreesOn (w : List (Slice κ (NoCoupon κ))) {L : NamedLine}
    {st st' : BeadState k H} (hw : IsWellFormed L st) (h : AgreesOn L st st') :
    value hv μ w L st' = value hv μ w L st :=
  value_congr hv μ w hw h

section Linear

variable {w : List (Slice κ (NoCoupon κ))} {t : List (TangleEnd κ)} (hp : IsPath t w [])
  {L : NamedLine} (hL : L.map Prod.snd = t.map Prod.snd)

include hp hL

/-- The value is linear in a bead on a point. -/
lemma exists_linear_bead {st : BeadState k H} (hw : IsWellFormed L st) {p : ℕ × Bool}
    (hpL : p ∈ L) :
    ∃ F : H →ₗ[k] k, ∀ c, value hv μ w L (st.bead p c) = F c := by
  obtain ⟨G, hG⟩ := exists_linear_setWord hv μ w hp hw hL _ (hw.start_mem hpL)
  refine ⟨G ∘ₗ (if p.2 then LinearMap.mulRight k (st.word (st.start p))
    else LinearMap.mulLeft k (st.word (st.start p))), fun c => ?_⟩
  rw [LinearMap.comp_apply, ← hG]
  simp only [BeadState.bead]
  cases p.2 <;> simp

/-- The value is linear in a leg put on a point. -/
lemma exists_linear_put {st : BeadState k H} (hw : IsWellFormed L st) {p : ℕ × Bool}
    (hpL : p ∈ L) :
    ∃ F : H →ₗ[k] k, ∀ c, value hv μ w L (st.put p c) = F c :=
  let ⟨G, hG⟩ := exists_linear_bead hv μ hp hL hw hpL
  ⟨G ∘ₗ leg p.2, fun _ => hG _⟩

/-- The value is bilinear in legs put on two points. -/
lemma exists_bilinear_put {st : BeadState k H} (hw : IsWellFormed L st) {p q : ℕ × Bool}
    (hpL : p ∈ L) (hqL : q ∈ L) (hne : p ≠ q) :
    ∃ F : H ⊗[k] H →ₗ[k] k, ∀ g h,
      value hv μ w L ((st.put p g).put q h) = F (g ⊗ₜ[k] h) := by
  choose G hG using fun g => exists_linear_put hv μ hp hL (hw.put p g) hqL
  choose G' hG' using fun h => exists_linear_put hv μ hp hL (hw.put q h) hpL
  have hc : ∀ g h, G g h = G' h g := fun g h => by
    rw [← hG, ← hG', put_comm hw hpL hqL hne]
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k (fun g h => G g h)
    (fun g g' h => by simp [hc]) (fun c g h => by simp [hc]) (fun g h h' => by simp)
    (fun c g h => by simp)), fun g h => by simp [hG]⟩

/-- The value is trilinear in legs put on three points. -/
lemma exists_trilinear_put {st : BeadState k H} (hw : IsWellFormed L st) {p q r : ℕ × Bool}
    (hpL : p ∈ L) (hqL : q ∈ L) (hrL : r ∈ L) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ F : H ⊗[k] (H ⊗[k] H) →ₗ[k] k, ∀ f g h,
      value hv μ w L (((st.put p f).put q g).put r h) = F (f ⊗ₜ[k] (g ⊗ₜ[k] h)) := by
  choose G hG using fun f => exists_bilinear_put hv μ hp hL (hw.put p f) hqL hrL hqr
  choose G' hG' using fun g => exists_bilinear_put hv μ hp hL (hw.put q g) hpL hrL hpr
  have hc : ∀ f g h, G f (g ⊗ₜ[k] h) = G' g (f ⊗ₜ[k] h) := fun f g h => by
    rw [← hG, ← hG', put_comm hw hpL hqL hpq]
  have hadd : ∀ f f' z, G (f + f') z = G f z + G f' z := fun f f' z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g h => simp [hc, TensorProduct.add_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]; ring
  have hsmul : ∀ (c : k) f z, G (c • f) z = c * G f z := fun c f z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g h =>
      rw [hc, hc, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
    | add a b ha hb => simp only [map_add, ha, hb]; ring
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k (fun f z => G f z) hadd hsmul
    (fun f z z' => by simp) (fun c f z => by simp)), fun f g h => by simp [hG]⟩

end Linear

end Canon.BeadCalculus

end
