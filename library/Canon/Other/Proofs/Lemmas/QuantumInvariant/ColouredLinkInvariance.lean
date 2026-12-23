import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Markov
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredMarkov

/-!
# Coloured numbers are invariants of framed links

The coloured number of a closed braid in Weyl modules, corrected by the twists of the crossings
between strands of one colour, is unchanged by labelled Markov moves. Two braids that close, with
labels, to one framed link thus have one coloured number, at every parameter.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_labelEquiv`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_isLabelledClosure`
-/

noncomputable section

namespace Canon.LusztigSpecialisation

open BraidGroup BraidWord TracedBraid

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k]
  {ζ s : kˣ} {J : Type*} [Fintype J] {g : J → I → ℕ}

/-- The twist exponent of a colour at a crossing of two strands of that colour. -/
abbrev selfCrossingExponent (D : CartanDatum I) [DecidableEq J] (g : J → I → ℕ) (a b : J) : ℤ :=
  if a = b then weylTwistExponent D (g a) else 0

omit [Fintype J] in
theorem selfCrossingExponent_comm [DecidableEq J] (a b : J) :
    selfCrossingExponent D g a b = selfCrossingExponent D g b a := by
  rcases eq_or_ne a b with rfl | h <;> simp [selfCrossingExponent, *, Ne.symm]

/-- At a transcendental parameter the coloured number, corrected by the twists of the self
crossings, is unchanged by labelled Markov moves. -/
theorem IsColouredInvariant.eq_of_labelEquiv [DecidableEq J]
    (hζ : Function.Injective (evalLaurent ζ)) (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {x y : Labelled J} (h : LabelEquiv 0 x y)
    {w : BraidWord x.1.1} {w' : BraidWord y.1.1} (hw : ofWord w = x.1.2) (hw' : ofWord w' = y.1.2)
    {a b : k}
    (ha : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) x.1.2 (fun p => x.2 p) a)
    (hb : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) y.1.2 (fun p => y.2 p) b) :
    a * (s ^ crossingLabelSum (selfCrossingExponent D g) w' (fun p => y.2 p) : kˣ) =
      b * (s ^ crossingLabelSum (selfCrossingExponent D g) w (fun p => x.2 p) : kˣ) := by
  set G := selfCrossingExponent D g
  have hG : ∀ a b, G a b = G b a := selfCrossingExponent_comm
  induction h generalizing a b with
  | refl x =>
    rw [ha.unique hD hb, crossingLabelSum_eq_of_ofWord_eq hG (hw.trans hw'.symm)]
  | symm x y _ ih => exact (ih hw' hw hb ha).symm
  | trans x y z hxy _ ih ih' =>
    have hc : IsConsistent 0 x := fun q _ hq => by
      have := ha.2.2.2.1 ⟨q, hq⟩
      rwa [strandPerm_apply _ hq]
    obtain ⟨u, hu⟩ := ofWord_surjective y.1.2
    obtain ⟨c, hc'⟩ := exists_isColouredInvariant_weylModule g hD hs y.1.2 (fun p => y.2 p)
      fun p => by
        have := (LabelEquiv.isConsistent_iff hxy).1 hc p (Nat.zero_le _) p.isLt
        rwa [strandPerm_apply _ p.isLt] at this
    have h₁ := ih hw hu ha hc'
    have h₂ := ih' hu hw' hc' hb
    refine mul_right_cancel₀ (Units.ne_zero (s ^ crossingLabelSum G u (fun p => y.2 p))) ?_
    rw [mul_right_comm, h₁, mul_right_comm, h₂, mul_right_comm]
  | rel x y h =>
    cases h with
    | @relabel n β f f' hff' =>
      have e : (fun p : Fin n => f p) = fun p : Fin n => f' p := funext fun p => hff' p p.isLt
      dsimp only at ha hb hw hw' ⊢
      rw [e] at ha ⊢
      rw [ha.unique hD hb, crossingLabelSum_eq_of_ofWord_eq hG (hw.trans hw'.symm)]
    | @conj n l hl β f =>
      have hf : ∀ p : Fin n, f (toPerm β p) = f p := ha.2.2.2.1
      have e : (fun p : Fin n => (f ∘ (strandPerm n (gen n l) : Equiv.Perm ℕ)) p) =
          (fun p : Fin n => f p) ∘ toPerm (gen n l) := funext fun p => by
        simp [strandPerm_apply _ p.isLt]
      dsimp only at hw hw' hb ha ⊢
      rw [e] at hb ⊢
      obtain ⟨v, hv, hsum⟩ := exists_crossingLabelSum_conj hG w (gen n l) (fun p => f p)
        (fun p => by rw [hw]; exact hf p)
      have hb' := ha.conjugate hD (gen n l)⁻¹
      rw [inv_inv] at hb'
      rw [show a = b from hb'.unique hD (by simpa [Equiv.Perm.inv_def] using hb),
        crossingLabelSum_eq_of_ofWord_eq hG (hw'.trans ((hw ▸ hv).symm)), hsum]
    | @stab n hp hn α β o f =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      dsimp only at hw hw' hb ha ⊢
      set c : Fin (m + 1) → J := fun p => f p
      have hlast : f (strandPerm (m + 1) α (m + 1 - 1)) = c (toPerm α (Fin.last m)) := by
        rw [Nat.add_sub_cancel, strandPerm_apply α (Nat.lt_succ_self m)]
        rfl
      have e : (fun p : Fin (m + 1 + 1) => Function.update f (m + 1)
          (f (strandPerm (m + 1) α (m + 1 - 1))) p) =
            Fin.snoc c (c (toPerm α (Fin.last m))) := funext fun p => by
        rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
        · rw [Fin.snoc_castSucc, Function.update_of_ne (by simpa using q.isLt.ne)]
          rfl
        · rw [Fin.snoc_last, Fin.val_last, Function.update_self, hlast]
      have hL : letter (m + 1 + 1) (m + 1 - 1) o = cond o (σ (Fin.last m)) (σ (Fin.last m))⁻¹ := by
        rw [letter, gen_of_lt (by omega)]
        congr 2
      rw [e] at hb ⊢
      rw [hL] at hw' hb
      obtain ⟨v, hv, hsum⟩ := exists_crossingLabelSum_stab hG w hw o c
        (Fin.snoc c (c (toPerm α (Fin.last m)))) (fun p => Fin.snoc_castSucc ..) (Fin.snoc_last ..)
      have h₁ := ha.conjugate hD α⁻¹
      rw [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, map_inv] at h₁
      have h₂ := (h₁.stabilisation hζ hD hs o).conjugate hD (widen β)⁻¹
      have hcol : (Fin.snoc (α := fun _ => J) (c ∘ toPerm α) ((c ∘ toPerm α) (Fin.last m))) ∘
          toPerm (widen β) = Fin.snoc c (c (toPerm α (Fin.last m))) := funext fun p => by
        have hc : ∀ q, c (toPerm α (toPerm β q)) = c q := fun q => by
          have := ha.2.2.2.1 q
          rwa [map_mul] at this
        rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
        · rw [Function.comp_apply, widen]
          erw [toPerm_inclusion_castSucc (m + 1) β]
          simp [hc]
        · rw [Function.comp_apply, widen]
          erw [toPerm_inclusion_last (m + 1) β]
          simp
      rw [inv_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.Perm.inv_def,
        Equiv.symm_symm, hcol,
        show (widen β)⁻¹ * BraidGroup.stabilization (m.succ_pos) (β * α) o * widen β =
            widen α * cond o (σ (Fin.last m)) (σ (Fin.last m))⁻¹ * widen β by
          rw [BraidGroup.stabilization, map_mul]
          simp only [widen, mul_assoc, inv_mul_cancel_left]
          rfl] at h₂
      rw [← h₂.unique hD hb, crossingLabelSum_eq_of_ofWord_eq hG (hw'.trans hv.symm), hsum,
        zpow_add, Units.val_mul]
      simp [G, selfCrossingExponent]
      ring

/-- Braids that close, with labels, to one framed link have one coloured number in Weyl modules,
at every parameter. -/
theorem IsColouredInvariant.eq_of_isLabelledClosure (hD : D.IsFiniteType) {F : SpatialFramedLink}
    {g : Fin F.numComponents → I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {f : Fin n → Fin F.numComponents} {f' : Fin m → Fin F.numComponents}
    (hl : β.IsLabelledClosure F f) (hl' : γ.IsLabelledClosure F f') {a b : k}
    (ha : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f a)
    (hb : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) γ f' b) : a = b := by
  classical
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨u', rfl⟩ := ofWord_surjective γ
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀def
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (s := qVar) hζ₀def.symm (ofWord u) f
    ha.2.2.2.1
  obtain ⟨z', hz'⟩ := exists_isColouredInvariant_weylModule g hD (s := qVar) hζ₀def.symm
    (ofWord u') f' hb.2.2.2.1
  refine hz.eq_of_generic hD hq ?_ ha hb
  suffices z = z' from this ▸ hz'
  rcases isEmpty_or_nonempty (Fin F.numComponents) with hJ | ⟨⟨j⟩⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => hJ.false (f ⟨0, hn⟩)
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hn => hJ.false (f' ⟨0, hn⟩)
    obtain rfl : u = u' := by
      rcases u with _ | ⟨l, _⟩
      · rcases u' with _ | ⟨l, _⟩
        · rfl
        · exact l.1.elim0
      · exact l.1.elim0
    obtain rfl : f = f' := Subsingleton.elim _ _
    exact hz.unique hD hz'
  let ext : ∀ {n : ℕ}, (Fin n → Fin F.numComponents) → ℕ → Fin F.numComponents := fun f q =>
    if h : q < _ then f ⟨q, h⟩ else j
  have hext : ∀ {n : ℕ} (f : Fin n → Fin F.numComponents) (p : Fin n), ext f p = f p :=
    fun f p => dif_pos p.isLt
  have h := BraidGroup.IsLabelledClosure.labelEquiv (hφ := F.isFraming) (hφ' := F.isFraming)
    hl hl' (hext f) (hext f')
  have e := IsColouredInvariant.eq_of_labelEquiv (g := g) (evalLaurent_qVar_pow_injective
    D.weightDenominator_pos) hD hζ₀def.symm h (w := u) (w' := u') rfl rfl (a := z) (b := z')
    (by simpa only [hext] using hz) (by simpa only [hext] using hz')
  simp only [hext] at e
  have hsum : crossingLabelSum (selfCrossingExponent D g) u f =
      crossingLabelSum (selfCrossingExponent D g) u' f' :=
    (hl.crossingLabelSum_eq selfCrossingExponent_comm id).trans
      (hl'.crossingLabelSum_eq selfCrossingExponent_comm id).symm
  rw [hsum] at e
  exact mul_right_cancel₀ (Units.ne_zero _) e

end Canon.LusztigSpecialisation
