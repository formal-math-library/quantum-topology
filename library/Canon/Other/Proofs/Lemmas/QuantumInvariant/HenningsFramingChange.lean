import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadValueColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsClosureValue

/-!
# The Hennings value of a closed braid with other framings

A curl on a strand puts the inverse of the ribbon element on it when it is positive, the ribbon
element when it is negative. So the value of a labelled closure with other framing numbers is the
value of the closed word with such beads on positions that lie on the reframed components.

## Main results

* `Canon.BraidBeads.twistBeads`: the beads of a list of curls on positions.
* `Canon.BraidGroup.IsLabelledClosure.isHenningsLinkValue_of_framingNumber`
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon

open SlicedTangle BraidGroup BraidWord BeadCalculus BeadCalculus.BeadState

universe u

namespace BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) {ι : Type*} [DecidableEq ι]

/-- The bead of a curl: the inverse of the ribbon element when it is positive. -/
def curlBead (o : Bool) : H := if o then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v

/-- The beads of curls on the positions. -/
def twistBeads (T : List (ι × Bool)) : ⨂[k] _ : ι, H :=
  (T.map fun e => single k e.1 (curlBead hv e.2)).prod

theorem curlBead_comm (o : Bool) (x : H) : curlBead hv o * x = x * curlBead hv o := by
  cases o
  · exact hv.mem_center x
  · exact ((Commute.units_inv_left (u := hv.isUnit.unit)
      (show Commute (hv.isUnit.unit : H) x from hv.mem_center x))).eq

theorem antipode_curlBead (o : Bool) : HopfAlgebra.antipode k (curlBead hv o) = curlBead hv o := by
  cases o
  · exact hv.antipode_eq
  · refine left_inv_eq_right_inv (a := v) ?_ hv.isUnit.mul_val_inv
    calc HopfAlgebra.antipode k ((hv.isUnit.unit⁻¹ : Hˣ) : H) * v
        = HopfAlgebra.antipode k (v * ((hv.isUnit.unit⁻¹ : Hˣ) : H)) := by
          rw [HopfAlgebra.antipode_mul_antidistrib, hv.antipode_eq]
      _ = 1 := by rw [hv.isUnit.mul_val_inv, HopfAlgebra.antipode_one]

/-- A central bead on one strand is central among the beads. -/
theorem commute_single_curlBead (p : ι) (o : Bool) (y : ⨂[k] _ : ι, H) :
    Commute (single k p (curlBead hv o)) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    refine Commute.smul_right ?_ r
    refine Commute.tprod (funext fun q => ?_)
    by_cases h : q = p
    · subst h; simpa using curlBead_comm hv o (g q)
    · simp [h]
  | add x y hx hy => exact hx.add_right hy

theorem commute_twistBeads (y : ⨂[k] _ : ι, H) :
    ∀ T : List (ι × Bool), Commute (twistBeads hv T) y
  | [] => Commute.one_left _
  | e :: T => by
    rw [twistBeads, List.map_cons, List.prod_cons]
    exact (commute_single_curlBead hv e.1 e.2 y).mul_left (commute_twistBeads y T)

end BraidBeads

namespace BraidWord

variable {κ : Type u} {n : ℕ}

/-- Curls on upward strands of a line, the strand at the position `p` being the one `p.rev` from
the left. -/
def curlsWord (c : Fin (n + 1) → κ) (T : List (Fin (n + 1) × Bool)) :
    List (Slice κ (NoCoupon κ)) :=
  T.flatMap fun e => (curlWord (c e.1.rev, true) e.2).map
    (Slice.whisker · ((upEnds c).take e.1.rev)
      ((upEnds c).drop (e.1.rev + 1) ++ dualEnds (upEnds c)))

theorem upEnds_eq_take_cons_drop (c : Fin (n + 1) → κ) (j : Fin (n + 1)) :
    upEnds c = (upEnds c).take j ++ (c j, true) :: (upEnds c).drop (j + 1) := by
  have hj : (j : ℕ) < (upEnds c).length := by
    simp only [upEnds_eq_ofFn, List.length_ofFn]; exact j.2
  have hg : (upEnds c)[(j : ℕ)] = (c j, true) := by simp only [upEnds_eq_ofFn, List.getElem_ofFn]
  conv_lhs => rw [← List.take_append_drop j (upEnds c), List.drop_eq_getElem_cons hj, hg]

/-- Curls can be taken away in plain diagrams. -/
theorem plainIsotopic_curlsWord (c : Fin (n + 1) → κ) : ∀ T : List (Fin (n + 1) × Bool),
    PlainIsotopic (upEnds c ++ dualEnds (upEnds c)) (upEnds c ++ dualEnds (upEnds c))
      (curlsWord c T) []
  | [] => .refl rfl
  | e :: T => by
    have h := (PlainIsotopic.uncurl (c e.1.rev, true) e.2).whisker ((upEnds c).take e.1.rev)
      ((upEnds c).drop (e.1.rev + 1) ++ dualEnds (upEnds c))
    rw [List.singleton_append, ← List.cons_append, ← List.append_assoc,
      ← upEnds_eq_take_cons_drop] at h
    exact h.append (plainIsotopic_curlsWord c T)

/-- The self-writhes of the curls. -/
theorem selfWrithe_curlsWord [DecidableEq κ] (c : Fin (n + 1) → κ) (i : κ) :
    ∀ T : List (Fin (n + 1) × Bool), selfWrithe i (curlsWord c T) =
      (T.map fun e => if c e.1.rev = i then (if e.2 then 1 else -1) else 0).sum
  | [] => by simp [curlsWord, selfWrithe, selfWeight]
  | e :: T => by
    rw [curlsWord, List.flatMap_cons, selfWrithe_append, selfWrithe_whisker, selfWrithe_curlWord,
      ← curlsWord, selfWrithe_curlsWord c i T]
    simp

end BraidWord

namespace BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ : Type u} {m : ℕ}

omit [HopfAlgebra k H] in
/-- The strands from the top beside the downward strands are well formed. -/
theorem isWellFormed_strandState (g : Fin (m + 1) → H) :
    IsWellFormed (strandLine (1 : Equiv.Perm (Fin (m + 1))) ++ returnLine (m + 1))
      (strandState (k := k) g) := by
  have hup : ∀ p : Fin (m + 1), ((p : ℕ), true) ∈
      strandLine (1 : Equiv.Perm (Fin (m + 1))) := fun p =>
    List.mem_ofFn.2 ⟨p.rev, by simp⟩
  have hdown : ∀ p : Fin (m + 1), (startName p, false) ∈ returnLine (m + 1) := fun p =>
    List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩
  have hcases : ∀ x ∈ strandLine (1 : Equiv.Perm (Fin (m + 1))) ++ returnLine (m + 1),
      ∃ p : Fin (m + 1), x = ((p : ℕ), true) ∨ x = (startName p, false) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      exact ⟨j.rev, .inl rfl⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨p, .inr rfl⟩
  have hpart : ∀ p : Fin (m + 1), (strandState (k := k) g).partner p = startName p ∧
      (strandState (k := k) g).partner (startName p) = p := fun p => by
    simp only [strandState, startName]
    exact ⟨if_pos p.isLt, by rw [if_neg (by omega)]; omega⟩
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [strandLine, returnLine, List.map_append, List.map_ofFn, List.map_map]
    refine List.nodup_append.2 ⟨List.nodup_ofFn.2 fun a b e => ?_,
      (List.nodup_finRange _).map fun a b e => Fin.ext (by simpa [startName] using e),
      fun a ha b hb => ?_⟩
    · exact Fin.rev_inj.1 (Fin.ext (by simpa using e))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      simp [startName]
      omega
  · obtain ⟨p, rfl | rfl⟩ := hcases x hx
    · rw [(hpart p).1]; exact List.mem_append_right _ (hdown p)
    · rw [(hpart p).2]; exact List.mem_append_left _ (hup p)
  · obtain ⟨p, rfl | rfl⟩ := hcases x hx
    · rw [(hpart p).1, (hpart p).2]
    · rw [(hpart p).2, (hpart p).1]

/-- Curls and then the rest of a closed word, on strands with beads. -/
theorem value_curlsWord (hμ : ∀ a b, μ (a * b) = μ (b * a)) (c : Fin (m + 1) → κ)
    (w : List (Slice κ (NoCoupon κ))) (hw : IsPath (upEnds c ++ dualEnds (upEnds c)) w [])
    (Φ : (⨂[k] _ : Fin (m + 1), H) → k)
    (hΦ : ∀ g, value hv μ w (strandLine (1 : Equiv.Perm (Fin (m + 1))) ++ returnLine (m + 1))
      (strandState g) = Φ (PiTensorProduct.tprod k g)) :
    ∀ (T : List (Fin (m + 1) × Bool)) (g : Fin (m + 1) → H),
      value hv μ (curlsWord c T ++ w)
          (strandLine (1 : Equiv.Perm (Fin (m + 1))) ++ returnLine (m + 1)) (strandState g) =
        Φ (twistBeads hv T * PiTensorProduct.tprod k g)
  | [], g => by simpa [curlsWord, twistBeads] using hΦ g
  | (p, o) :: T, g => by
    set j := p.rev with hj
    set A := (strandLine (1 : Equiv.Perm (Fin (m + 1)))).take j with hA
    set B := (strandLine (1 : Equiv.Perm (Fin (m + 1)))).drop (j + 1) ++ returnLine (m + 1) with hB
    have hline : strandLine (1 : Equiv.Perm (Fin (m + 1))) ++ returnLine (m + 1) =
        A ++ ((p : ℕ), true) :: B := by
      have hlt : (j : ℕ) < (strandLine (1 : Equiv.Perm (Fin (m + 1)))).length := by
        simp only [strandLine, List.length_ofFn]; exact j.2
      have hg : (strandLine (1 : Equiv.Perm (Fin (m + 1))))[(j : ℕ)] = ((p : ℕ), true) := by
        simp only [strandLine, List.getElem_ofFn, Fin.eta, hj, Fin.rev_rev, Equiv.Perm.one_apply]
      conv_lhs => rw [← List.take_append_drop j (strandLine (1 : Equiv.Perm (Fin (m + 1)))),
        List.drop_eq_getElem_cons hlt, hg]
      simp [hA, hB]
    have hrest : IsPath (upEnds c ++ dualEnds (upEnds c)) (curlsWord c T ++ w) [] :=
      (plainIsotopic_curlsWord c T).1.append hw
    rw [curlsWord, List.flatMap_cons, List.append_assoc, ← curlsWord]
    simp only [curlWord, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Slice.whisker, List.append_nil]
    have key := value_curl_right hv μ (l := (upEnds c).take j)
      (r := (upEnds c).drop (j + 1) ++ dualEnds (upEnds c)) (A := A) (B := B)
      (z := ((p : ℕ), true)) (st := strandState g) hμ (c p.rev, true) o hrest
      (by simp [hA, strandLine, upEnds_eq_ofFn]) (by
        rw [← hline]
        simp [strandLine, returnLine, upEnds_eq_ofFn, dualEnds, TangleEnd.flip, List.map_ofFn,
          Function.comp_def, ← List.replicate_succ', List.ofFn_const]) rfl
      (hline ▸ isWellFormed_strandState g)
    simp only [List.cons_append, List.nil_append] at key
    rw [hline]
    refine key.trans ?_
    rw [put_true, show (if o then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v) = curlBead hv o from rfl,
      antipode_curlBead, strandState_bead, ← hline, value_curlsWord hμ c w hw Φ hΦ T]
    refine congrArg Φ ?_
    simp only [twistBeads, List.map_cons, List.prod_cons]
    rw [(commute_single_curlBead hv p o _).eq, mul_assoc, single_eq_tprod,
      PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (congrArg _ (funext fun q => ?_))
    by_cases h : q = p
    · subst h; simp
    · simp [h]

end BraidBeads

namespace BraidGroup

open BraidBeads CableFormula

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H} {χ : H →ₗ[k] k}

/-- **The Hennings value of a closed braid with other framings.** When the framings `φ` differ
from those of a labelled closure by the signs of the curls `T` on the components of their
positions, the value is that of the closed word with the beads of these curls. -/
theorem IsLabelledClosure.isHenningsLinkValue_of_framingNumber (hv : IsRibbonElement R v)
    (hχ : IsInvariantIntegral χ) {m : ℕ} {w : BraidWord (m + 1)} {F : SpatialFramedLink}
    {f : Fin (m + 1) → Fin F.numComponents} (h : IsLabelledClosure (ofWord w) F f)
    {φ : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (F.curve i) (φ i)} {T : List (Fin (m + 1) × Bool)}
    (hT : ∀ i, (⟨F.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber i = F.framingNumber i +
      (T.map fun e => if f e.1 = i then (if e.2 then 1 else -1) else 0).sum) :
    IsHenningsLinkValue hv χ ⟨F.toLink, φ, hφ⟩
      (cycleTrace (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)))
        (toPerm (ofWord w))⁻¹
        (closingBeads hv (Fin (m + 1)) * (wordBeads hv w * twistBeads hv T))) := by
  have had := isAdInvariant_of_mul_comm hχ.mul_comm
  have hμ := circleFunctional_cyclic hv had
  set μ := χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)) with hμdef
  set F' : SpatialFramedLink := ⟨F.toLink, φ, hφ⟩ with hF'
  -- a diagram of the new framed link, numbered by the components
  obtain ⟨n, β', f', hf'⟩ := BraidGroup.exists_isLabelledClosure F'
  rcases n with _ | n
  · obtain ⟨p, -⟩ := hf'.surjective (f 0)
    exact p.elim0
  obtain ⟨w₀, -, hrep⟩ := hf'.isFramedClosure
  have ht₀ : BraidWord.topColours (fun _ : Fin (n + 1) => ())
      (w₀.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = fun _ => () := rfl
  set d₀ := closeUp (BraidWord.cutClosure (Coupon := NoCoupon Unit) (fun _ : Fin (n + 1) => ())
    (w₀.map (Prod.map Fin.rev _root_.id)) ht₀) with hd₀
  have hrep₀ : d₀.linkDiagram.RepresentsFramed F' := by
    rw [hd₀, BraidWord.linkDiagram_closeUp_cutClosure]; exact hrep
  obtain ⟨d', hd', hfor⟩ := SlicedTangle.exists_isNumberedDiagram hrep₀
  refine ⟨hχ, d₀, UnorientedDiagram.RepresentsFramed.of_linkDiagram hrep₀
    (UnorientedDiagram.isIso_refl _), ?_⟩
  rw [← value_eq_adInvariantEvaluation hv had, ← hfor]
  refine (value_colourStrands hv μ _ d'.slices [] _).trans ?_
  -- the numbered diagram of the closure, with the curls
  obtain ⟨w', hw', hc', hdw'⟩ := h.exists_isNumberedDiagram
  set c := f ∘ Fin.rev with hcdef
  have hc := h.topColours_rev
  have hiso := BraidWord.wordIsotopic_closeUp c hw'.symm hc hc'
  set s := upEnds c with hs
  set W := (BraidWord.wordSlices (Coupon := NoCoupon (Fin F.numComponents)) c
    (w.map (Prod.map Fin.rev _root_.id))).map (Slice.whisker · [] (dualEnds s)) ++ capsWord s
  have hW : IsPath (s ++ dualEnds s) W [] := by
    have := (BraidWord.isPath_wordSlices (Coupon := NoCoupon (Fin F.numComponents)) c
      (w.map (Prod.map Fin.rev _root_.id))).whisker [] (dualEnds s)
    rw [hc] at this
    exact (show IsPath (s ++ dualEnds s) _ (s ++ dualEnds s) from this).append (isPath_capsWord s)
  have hslices : (closeUp (BraidWord.cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c
      (w.map (Prod.map Fin.rev _root_.id)) hc)).slices = cupsWord s ++ ([] ++ W) := by
    simp [BraidWord.slices_closeUp_cutClosure, W, hs]
  rw [hslices] at hiso
  set S := cupsWord s ++ (BraidWord.curlsWord c T ++ W) with hS
  have hplain : PlainIsotopic [] [] S (cupsWord s ++ ([] ++ W)) :=
    (PlainIsotopic.refl (isPath_cupsWord s)).append
      ((BraidWord.plainIsotopic_curlsWord c T).append (.refl hW))
  have he : PlainIsotopic [] [] S d'.slices :=
    (hplain.trans hiso.plain).trans
      (plainIsotopic_of_isNumberedDiagram (M := F.toLink) (φ := F.framing) (φ' := φ) hdw' hd')
  have hconn : ColourConnected S :=
    hdw'.colourConnected.of_plainIsotopic (hplain.trans hiso.plain).symm
  have hsw : ∀ i, selfWrithe i S = selfWrithe i d'.slices := fun i => by
    refine Eq.trans ?_ ((hd'.selfWrithe_eq i).trans (hT i)).symm
    rw [← hdw'.selfWrithe_eq i, ← hiso.selfWrithe_eq i, hS]
    simp only [selfWrithe_append, BraidWord.selfWrithe_curlsWord, hcdef, Function.comp_apply,
      Fin.rev_rev, List.nil_append]
    ring
  obtain ⟨hp, hp', heq⟩ := wordIsotopic_of_plainIsotopic he hconn hsw
  refine (value_eq_of_equivalent hv hμ heq rfl ⟨by simp, by simp, by simp⟩).symm.trans ?_
  -- the value of the diagram with the curls
  show value hv μ S [] _ = _
  rw [hS, value_cupsWord_start hv μ c, value_curlsWord hv μ hμ c W hW
    (fun x => cycleTrace μ (toPerm (ofWord w))⁻¹
      (wordBeads hv w * x * closingBeads hv (Fin (m + 1)))) (fun g => ?_) T 1]
  · rw [← PiTensorProduct.one_def, mul_one, mul_assoc,
      (commute_twistBeads hv (closingBeads hv (Fin (m + 1))) T).eq, ← mul_assoc, ← mul_assoc,
      wordBeads, ← (commute_closingBeads hv (natLetters w) _
        (fun _ => CableFormula.add_two_le_of_mem_natLetters (w := w)) injOn_topName).eq]
  · rw [value_strandLine hv μ hμ (dualEnds s) s (by simp [hs, upEnds_eq_ofFn])
      (by simp [hs, upEnds_eq_ofFn]) w c 1 g, one_mul, rename_one_perm]

end BraidGroup

end Canon

end
