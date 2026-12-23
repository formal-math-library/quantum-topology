/-
Wajnryb's relations on the standard surface.
-/
import Canon.Surface.HyperellipticHomeomorph
import Canon.Surface.Wajnryb.Proofs.Relations.HalfTurnAction
import Canon.Surface.Wajnryb.Proofs.Relations.ModelWords
import Canon.Surface.Wajnryb.Proofs.Relations.PairTurn

/-!
# Wajnryb's relations on the standard surface

On the standard surface the auxiliary words name the twists about the other boundary circle and
about the curves of the lantern, the chain and lantern relations hold, and the word of the
hyperelliptic involution is the class of the half turn about the axis, which keeps the last curve
of the chain.

## Main definitions

* `Canon.StandardSurface.halfTurnHomeo`: the half turn in the group of homeomorphisms.
* `Canon.StandardSurface.otherCurve`, `Canon.StandardSurface.skipCurve`: the auxiliary curves.

## Main results

* `Canon.StandardSurface.TwistPairs.chain`, `Canon.StandardSurface.TwistPairs.lantern`
* `Canon.StandardSurface.TwistPairs.hyperWord_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open _root_.Surface.Wajnryb (otherMover otherWord skipMover shiftMover widenMover lanternWord
  holesWord holesMover upWord downWord hyperWord)

variable {g : ℕ}

variable (g) in
/-- The half turn about the axis in the group of homeomorphisms. -/
def halfTurnHomeo : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
  toHomeo (halfTurnDiffeo g) (isOrientationPreserving_halfTurn _)

variable (g) in
/-- The half turn about the middle of the first two holes as a diffeomorphism. -/
def pairTurn (hg : 2 ≤ g) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  holesTurnDiffeo g (show 0 < 2 by norm_num) hg 1

variable (g) in
/-- The other boundary circle: the circle round the first two holes on the lower sheet. -/
def otherCurve : Set (Surface g) := halfTurnDiffeo g '' roundCircle g 0 2

variable (g) in
/-- The curve of the lantern round the first and third holes. -/
def skipCurve (hg : 2 ≤ g) : Set (Surface g) := pairTurn g hg '' roundCircle g 1 3

/-- The half turn is a hyperelliptic homeomorphism. -/
theorem isHyperelliptic_halfTurnHomeo (g : ℕ) :
    _root_.Surface.IsHyperellipticHomeomorph (leftOrientation g) g (halfTurnHomeo g) := by
  refine ⟨(halfTurn g).left_inv, ?_, (closedOriented g).isOfType⟩
  show (Function.fixedPoints (halfTurn g)).ncard = _
  rw [fixedPoints_halfTurn, ← Nat.card_coe_set_eq, Nat.card_range_of_injective
      injective_axisPoint,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- The half turn on the products of the loops round the first holes. -/
theorem loopAction_halfTurn_prefixProd {l : ℕ} (hl : l ≤ g) :
    loopAction (halfTurnDiffeo g) halfTurnDiffeo_base (prefixProd (loops g).x l) =
      (prefixProd (loops g).y l)⁻¹ := by
  induction l with
  | zero => rw [prefixProd_zero, map_one, prefixProd_zero, inv_one]
  | succ l ih =>
    rw [prefixProd_succ, prefixProd_succ, map_mul, ih (by omega), loopAction_halfTurn_x hl]
    group

/-- Automorphisms that agree on the loops are equal. -/
theorem loopGroup_aut_ext {a b : MulAut (LoopGroup g)}
    (hx : ∀ l < g, a ((loops g).x l) = b ((loops g).x l))
    (hs : ∀ l < g, a ((loops g).s l) = b ((loops g).s l)) : a = b := by
  have hp : ∀ l ≤ g, a (prefixProd (loops g).x l) = b (prefixProd (loops g).x l) := fun l hl => by
    induction l with
    | zero => rw [prefixProd_zero, map_one, map_one]
    | succ l ih => rw [prefixProd_succ, map_mul, map_mul, ih (by omega), hx l hl]
  refine MulEquiv.ext fun z => ?_
  obtain ⟨w, rfl⟩ := presentation_surjective z
  refine DFunLike.congr_fun (f := a.toMonoidHom.comp (presentation g))
    (g := b.toMonoidHom.comp (presentation g)) (PresentedGroup.ext fun p => ?_) w
  have e : presentation g (PresentedGroup.of p) = (loops g).standard g p := by
    rw [presentation, representationOfTuple, PresentedGroup.toGroup.of]
  show a (presentation g (PresentedGroup.of p)) = b (presentation g (PresentedGroup.of p))
  rw [e, Tuple.standard, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hp _ p.1.isLt.le]
  split_ifs
  · rw [hs _ p.1.isLt]
  · rw [hx _ p.1.isLt]

/-- Pairs with one automorphism have one class. -/
theorem pairClass_eq_of_pairAut_eq (hg : 1 ≤ g) {q q' : pairGroup g}
    (h : pairAut g q = pairAut g q') : pairClass g q = pairClass g q' :=
  (closedOriented g).mk_eq_mk_of_induces hg bijective_id q.2
    (show (q'.1.1 : Surface g ≃ₜ Surface g).Induces _ q.1.2 from
      (show q.1.2 = q'.1.2 from h) ▸ q'.2)

namespace TwistPairs

variable (D : TwistPairs g)

/-- The first three holes form a block. -/
theorem blockAction (hg : 3 ≤ g) :
    _root_.Surface.Wajnryb.IsBlockAction (pairAut g ∘ D.pair) ((loops g).x 0) ((loops g).x 1)
      ((loops g).x 2) ((loops g).s 0) ((loops g).s 1) ((loops g).s 2) ((loops g).s 3) :=
  D.isChainAction.isBlockAction hg

/-- The mover of the curve round the holes `c 3` and `c 5`. -/
theorem shift (hg : 3 ≤ g) {h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hh : QuotientGroup.mk h = shiftMover D.twist) :
    _root_.Surface.IsotopicWithCompactSupport
      ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) (roundCircle g 1 3) := by
  refine isotopic_image_of_pairClass (q := shiftMover D.pair) ?_
    (hh.trans (by simp [shiftMover, skipMover, twist]))
  refine isotopic_image_roundCircle (by norm_num) (by omega) (by norm_num) hg _ ?_
  have e : roundLoop g 1 3 = (loops g).x 1 * (loops g).x 2 := by
    rw [roundLoop, prefixProd_succ _ 2, prefixProd_succ _ 1, mul_assoc, inv_mul_cancel_left]
  rw [show pairAut g (shiftMover D.pair) = shiftMover (pairAut g ∘ D.pair) by
    simp [shiftMover, skipMover], roundLoop_two, (D.blockAction hg).shiftMover_apply, e]

/-- The mover of the curve round the holes `c 1` and `c 5`. -/
theorem skip (hg : 3 ≤ g) {h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hh : QuotientGroup.mk h = skipMover D.twist) :
    _root_.Surface.IsotopicWithCompactSupport
      ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) (skipCurve g (by omega)) := by
  refine isotopic_image_of_pairClass (q := skipMover D.pair) ?_
    (hh.trans (by simp [skipMover, twist]))
  obtain ⟨a, har, ha⟩ := exists_roundCurve (g := g) (show 0 < 2 by norm_num) (by omega)
  obtain ⟨a', har', ha'⟩ := exists_roundCurve (g := g) (show 1 < 3 by norm_num) hg
  obtain ⟨b, hbr, hb⟩ := exists_imageCurve (pairTurn g (by omega))
    (holesTurnDiffeo_base _ _ 1) a' ha'
  rw [← har, skipCurve, ← har', ← hbr]
  refine _root_.Surface.isotopic_image_of_induces (leftOrientation g) (skipMover D.pair).2 a b ha hb
    (.inl ?_) (inv_ne_one.2 (roundLoop_ne_one (by norm_num) (by omega)))
  have e : roundLoop g 1 3 = (loops g).x 1 * (loops g).x 2 := by
    rw [roundLoop, prefixProd_succ _ 2, prefixProd_succ _ 1, mul_assoc, inv_mul_cancel_left]
  show IsConj (pairAut g (skipMover D.pair) _) _
  rw [show pairAut g (skipMover D.pair) = skipMover (pairAut g ∘ D.pair) by simp [skipMover],
    map_inv, roundLoop_two, (D.blockAction hg).skipMover_apply, map_inv, e]
  convert IsConj.refl _ using 2
  exact loopAction_pairTurn hg

/-- The mover of the curve round all three holes. -/
theorem widen (hg : 3 ≤ g) {h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hh : QuotientGroup.mk h = widenMover D.twist) :
    _root_.Surface.IsotopicWithCompactSupport
      ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) (roundCircle g 0 3) :=
  (D.holes (by omega) 3 (by norm_num) hg).2 (by norm_num) h
    (hh.trans (by simp [holesMover, holesWord, widenMover]))

/-- The mover of the other boundary circle. -/
theorem other (hg : 3 ≤ g) {h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))}
    (hh : QuotientGroup.mk h = otherMover D.twist) :
    _root_.Surface.IsotopicWithCompactSupport
      ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) (otherCurve g) := by
  refine isotopic_image_of_pairClass (q := otherMover D.pair) ?_
    (hh.trans (by simp [otherMover, twist]))
  obtain ⟨a, har, ha⟩ := exists_roundCurve (g := g) (show 0 < 2 by norm_num) (by omega)
  obtain ⟨b, hbr, hb⟩ := exists_imageCurve (halfTurnDiffeo g) halfTurnDiffeo_base a ha
  rw [otherCurve, ← har, ← hbr]
  refine _root_.Surface.isotopic_image_of_induces (leftOrientation g) (otherMover D.pair).2 a b ha
    hb (.inl ?_) (inv_ne_one.2 (roundLoop_ne_one (by norm_num) (by omega)))
  show IsConj (pairAut g (otherMover D.pair) _) _
  rw [show pairAut g (otherMover D.pair) = otherMover (pairAut g ∘ D.pair) by simp [otherMover],
    map_inv, roundLoop_two, (D.blockAction hg).otherMover_apply, map_inv, ← roundLoop_two,
    show roundLoop g 0 2 = prefixProd (loops g).x 2 by
      rw [roundLoop, prefixProd_zero, inv_one, one_mul],
    loopAction_halfTurn_prefixProd (by omega), inv_inv, prefixProd_succ, prefixProd_succ,
    prefixProd_zero, one_mul]
  refine isConj_iff.2 ⟨(loops g).s 2, ?_⟩
  simp only [Tuple.y]
  group

/-- A twist of the configuration with a representative of a mover is one about the image. -/
theorem isLeftDehnTwist_conj (w : _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)))
    {C : Set (Surface g)} (hC : ∀ h : _root_.Surface.homeoGroup (leftOrientation g)
      (∅ : Set (Surface g)), QuotientGroup.mk h = w →
      _root_.Surface.IsotopicWithCompactSupport
        ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) C) :
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) C (w * D.twist 0 * w⁻¹) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
  exact ((D.isLeftDehnTwist 0 (Nat.zero_le _)).conj h).of_isotopic (hC h rfl)

/-- The lantern words are the twists about the curves of the lantern. -/
theorem isLeftDehnTwist_lantern (hg : 3 ≤ g) :
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g 1 3)
        (lanternWord D.twist 0) ∧
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (skipCurve g (by omega))
        (lanternWord D.twist 1) ∧
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g 0 3)
        (lanternWord D.twist 2) :=
  ⟨D.isLeftDehnTwist_conj _ fun _ => D.shift hg, D.isLeftDehnTwist_conj _ fun _ => D.skip hg,
    D.isLeftDehnTwist_conj _ fun _ => D.widen hg⟩

/-- Beyond the first three holes the twists of the first five curves fix the loops. -/
theorem pairAut_mem_stabilizer (hg : 3 ≤ g) {l : ℕ} (hl : 3 ≤ l) (hlg : l < g) {i : ℕ}
    (hi : i ≤ 5) :
    pairAut g (D.pair i) ∈ MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).x l) ⊓
      MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).s l) := by
  have h := D.isChainAction
  simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAut.smul_def]
  rcases (show i = 0 ∨ i = 2 * 0 + 1 ∨ i = 2 * 0 + 2 ∨ i = 2 * 1 + 1 ∨ i = 2 * 1 + 2 ∨
      i = 2 * 2 + 1 by omega) with e | e | e | e | e | e <;> subst e
  · exact ⟨(h.zero_x l hlg).trans (if_neg (by omega)), (h.zero_s l hlg).trans (if_neg (by omega))⟩
  · exact ⟨h.odd_x 0 (by omega) l hlg, (h.odd_s 0 (by omega) l hlg).trans (if_neg (by omega))⟩
  · exact ⟨((h.even_x 0 (by omega) l hlg).trans (if_neg (by omega))).trans (if_neg (by omega)),
      h.even_s 0 (by omega) l hlg⟩
  · exact ⟨h.odd_x 1 (by omega) l hlg, (h.odd_s 1 (by omega) l hlg).trans (if_neg (by omega))⟩
  · exact ⟨((h.even_x 1 (by omega) l hlg).trans (if_neg (by omega))).trans (if_neg (by omega)),
      h.even_s 1 (by omega) l hlg⟩
  · exact ⟨h.odd_x 2 (by omega) l hlg, (h.odd_s 2 (by omega) l hlg).trans (if_neg (by omega))⟩

/-- **The chain relation.** -/
theorem chain (hg : 3 ≤ g) :
    (D.twist 1 * D.twist 2 * D.twist 3) ^ 4 = D.twist 0 * otherWord D.twist := by
  have key : pairClass g ((D.pair 1 * D.pair 2 * D.pair 3) ^ 4) =
      pairClass g (D.pair 0 * otherWord D.pair) := by
    refine pairClass_eq_of_pairAut_eq (by omega) ?_
    have hB := (D.blockAction hg).chain_apply
    simp only [map_mul, map_pow, _root_.Surface.Wajnryb.map_otherWord]
    have hfix : ∀ l, 3 ≤ l → l < g →
        ∀ z ∈ [(loops g).x l, (loops g).s l],
          ((pairAut g (D.pair 1) * pairAut g (D.pair 2) * pairAut g (D.pair 3)) ^ 4) z =
            (pairAut g (D.pair 0) * otherWord (pairAut g ∘ D.pair)) z := by
      intro l hl hlg z hz
      have m := fun i hi => D.pairAut_mem_stabilizer hg hl hlg (i := i) hi
      have h1 := Subgroup.pow_mem _ (mul_mem (mul_mem (m 1 (by norm_num)) (m 2 (by norm_num)))
        (m 3 (by norm_num))) 4
      have hM : otherMover (pairAut g ∘ D.pair) ∈ MulAction.stabilizer (MulAut (LoopGroup g))
          ((loops g).x l) ⊓ MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).s l) :=
        mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (m 4 (by norm_num))
          (m 3 (by norm_num))) (m 2 (by norm_num))) (m 1 (by norm_num))) (m 1 (by norm_num)))
          (m 2 (by norm_num))) (m 3 (by norm_num))) (m 4 (by norm_num))
      have h2 := mul_mem (m 0 (by norm_num)) (mul_mem (mul_mem hM (m 0 (by norm_num)))
        (inv_mem hM))
      simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAut.smul_def] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
    refine loopGroup_aut_ext (fun l hl => ?_) fun l hl => ?_ <;>
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with e | e | e | e <;>
      first
        | (subst e; exact hB _ (by simp))
        | exact hfix l e hl _ (by simp)
  simpa [twist, _root_.Surface.Wajnryb.map_otherWord] using key

/-- **The lantern relation.** -/
theorem lantern (hg : 3 ≤ g) :
    D.twist 0 * lanternWord D.twist 1 * lanternWord D.twist 0 =
      D.twist 1 * D.twist 3 * D.twist 5 * lanternWord D.twist 2 := by
  obtain ⟨q, hq, hqx, hqs⟩ := exists_roundPair (g := g) (show 0 < 3 by norm_num) hg
  have hN : roundLoop g 0 3 = (loops g).x 0 * (loops g).x 1 * (loops g).x 2 := by
    rw [roundLoop, prefixProd_succ, prefixProd_succ, prefixProd_succ, prefixProd_zero, one_mul,
      inv_one, one_mul]
  have hw : lanternWord D.twist 2 = pairClass g q :=
    ((D.isLeftDehnTwist_lantern hg).2.2).eq (Sg := closedOriented g) hq
  have key : pairClass g (D.pair 0 * lanternWord D.pair 1 * lanternWord D.pair 0) =
      pairClass g (D.pair 1 * D.pair 3 * D.pair 5 * q) := by
    refine pairClass_eq_of_pairAut_eq (by omega) ?_
    have hB := (D.blockAction hg).lantern_apply (R := pairAut g q)
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp [hqx, hN])
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp [hqs, hN])
    simp only [map_mul, _root_.Surface.Wajnryb.map_lanternWord]
    have hfix : ∀ l, 3 ≤ l → l < g → ∀ z ∈ [(loops g).x l, (loops g).s l],
        (pairAut g (D.pair 0) * lanternWord (pairAut g ∘ D.pair) 1 *
            lanternWord (pairAut g ∘ D.pair) 0) z =
          (pairAut g (D.pair 1) * pairAut g (D.pair 3) * pairAut g (D.pair 5) * pairAut g q) z := by
      intro l hl hlg z hz
      have m := fun i hi => D.pairAut_mem_stabilizer hg hl hlg (i := i) hi
      have hq' : pairAut g q ∈ MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).x l) ⊓
          MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).s l) := by
        simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAut.smul_def, hqx, hqs]
        exact ⟨if_neg (by omega), if_neg (by omega)⟩
      have hS : skipMover (pairAut g ∘ D.pair) ∈ MulAction.stabilizer (MulAut (LoopGroup g))
          ((loops g).x l) ⊓ MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).s l) :=
        mul_mem (mul_mem (mul_mem (m 4 (by norm_num)) (m 5 (by norm_num))) (m 3 (by norm_num)))
          (m 4 (by norm_num))
      have hS' : shiftMover (pairAut g ∘ D.pair) ∈ MulAction.stabilizer (MulAut (LoopGroup g))
          ((loops g).x l) ⊓ MulAction.stabilizer (MulAut (LoopGroup g)) ((loops g).s l) :=
        mul_mem (mul_mem (mul_mem (mul_mem (m 2 (by norm_num)) (m 3 (by norm_num)))
          (m 1 (by norm_num))) (m 2 (by norm_num))) hS
      have h1 : pairAut g (D.pair 0) * lanternWord (pairAut g ∘ D.pair) 1 *
          lanternWord (pairAut g ∘ D.pair) 0 ∈ _ :=
        mul_mem (mul_mem (m 0 (by norm_num))
          (mul_mem (mul_mem hS (m 0 (by norm_num))) (inv_mem hS)))
          (mul_mem (mul_mem hS' (m 0 (by norm_num))) (inv_mem hS'))
      have h2 := mul_mem (mul_mem (mul_mem (m 1 (by norm_num)) (m 3 (by norm_num)))
        (m 5 (by norm_num))) hq'
      simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAut.smul_def] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
    refine loopGroup_aut_ext (fun l hl => ?_) fun l hl => ?_ <;>
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with e | e | e | e <;>
      first
        | (subst e; exact hB _ (by simp))
        | exact hfix l e hl _ (by simp)
  rw [hw]
  simpa [twist, _root_.Surface.Wajnryb.map_lanternWord] using key

/-- **The word of the hyperelliptic involution is the half turn.** -/
theorem hyperWord_eq (hg : 2 ≤ g) :
    (QuotientGroup.mk (halfTurnHomeo g) : _root_.Surface.HomeoMod (leftOrientation g)
      (∅ : Set (Surface g))) = hyperWord g D.twist := by
  obtain ⟨q, hq, hqx, hqs⟩ := exists_roundPair (g := g) (show 0 < g by omega) le_rfl
  have hN : roundLoop g 0 g = prefixProd (loops g).x g := by
    rw [roundLoop, prefixProd_zero, inv_one, one_mul]
  have hw : holesWord D.twist g = pairClass g q :=
    ((D.holes hg g (by omega) le_rfl).1).eq (Sg := closedOriented g) hq
  set t : pairGroup g := ⟨(halfTurnHomeo g, loopAut (halfTurnDiffeo g) halfTurnDiffeo_base),
    induces_loopAut (fun _ => rfl) _⟩
  have key : pairClass g t = pairClass g (q * downWord g D.pair * upWord g D.pair * q) := by
    refine pairClass_eq_of_pairAut_eq (by omega) ?_
    simp only [map_mul, _root_.Surface.Wajnryb.map_downWord, _root_.Surface.Wajnryb.map_upWord]
    have h := D.isChainAction.hyper_apply (by omega) relation_loops (R := pairAut g q)
      (fun l hl => by rw [hqx, hN, if_pos ⟨Nat.zero_le l, hl⟩])
      (fun l hl => by rw [hqs, hN, if_pos ⟨Nat.zero_le l, hl⟩])
    refine loopGroup_aut_ext (fun l hl => ?_) fun l hl => ?_
    · rw [(h l hl).1]
      exact loopAction_halfTurn_x hl
    · rw [(h l hl).2]
      exact loopAction_halfTurn_s hl
  refine key.trans ?_
  simp [hyperWord, hw, _root_.Surface.Wajnryb.map_downWord, _root_.Surface.Wajnryb.map_upWord]
  rfl

end TwistPairs

/-- The half turn keeps the last curve of the chain up to isotopy. -/
theorem isotopic_halfTurn_last (hg : 1 ≤ g) :
    _root_.Surface.IsotopicWithCompactSupport
      ((halfTurnHomeo g : Surface g ≃ₜ Surface g) '' roundCircle g 0 g) (roundCircle g 0 g) := by
  obtain ⟨a, har, ha⟩ := exists_roundCurve (g := g) (show 0 < g by omega) le_rfl
  rw [← har]
  refine _root_.Surface.isotopic_image_of_induces (leftOrientation g)
    (induces_loopAut (φ := halfTurnDiffeo g) (fun _ => rfl) halfTurnDiffeo_base) a a ha ha
    (.inr ?_) (inv_ne_one.2 (roundLoop_ne_one (by omega) le_rfl))
  rw [loopAut_apply, roundLoop, prefixProd_zero, inv_one, one_mul, map_inv,
    loopAction_halfTurn_prefixProd le_rfl, inv_inv, inv_inv]
  exact (show prefixProd (loops g).y g = prefixProd (loops g).x g from relation_loops) ▸ IsConj.refl _

/-- The hyperelliptic word commutes with the twist about the last curve. -/
theorem TwistPairs.commute_hyper (D : TwistPairs g) (hg : 2 ≤ g) :
    Commute (hyperWord g D.twist) (holesWord D.twist g) := by
  have h := (D.holes hg g (by omega) le_rfl).1
  rw [← D.hyperWord_eq hg]
  refine mul_inv_eq_iff_eq_mul.1 ?_
  exact ((h.conj (halfTurnHomeo g)).of_isotopic (isotopic_halfTurn_last (by omega))).eq
    (Sg := closedOriented g) h

end Canon.StandardSurface

end
