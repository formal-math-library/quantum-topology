import Canon.Other.Proofs.Lemmas.StableHomotopy.CubeSymmetry
import Canon.Other.Proofs.Lemmas.StableHomotopy.EqualClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift

/-!
# Maps to loops with an inverse one stage later

A map of spectra to the loops of a shift is a stable equivalence if each level has a map back
into the next one such that one composite is the suspension and the other is homotopic to the
reversed suspension.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval Topology
open Topology.Homotopy

/-- The rotation of the coordinates by one step, the last one first. -/
def lastFirst (m : ℕ) : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).symm

@[simp]
theorem lastFirst_zero (m : ℕ) : lastFirst m 0 = Fin.last m := by
  rw [lastFirst, Equiv.symm_apply_eq, finRotate_last]

@[simp]
theorem lastFirst_succ {m : ℕ} (i : Fin m) : lastFirst m i.succ = i.castSucc := by
  rw [lastFirst, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]

theorem comp_lastFirst {m : ℕ} (y : Fin (m + 1) → I) :
    y ∘ lastFirst m = Fin.cons (y (Fin.last m)) (Fin.init y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.init]

/-- Rotating the coordinates of suspended loops is surjective up to homotopy. -/
theorem exists_homotopic_permLoop_suspendLoop {E : Spectrum} {n m : ℕ}
    (g : Ω^ (Fin m) (E.space n) (E.base n)) :
    ∃ g' : Ω^ (Fin m) (E.space n) (E.base n),
      GenLoop.Homotopic (permLoop (lastFirst m) (E.suspendLoop g')) (E.suspendLoop g) := by
  rcases homotopic_permLoop (x := E.base (n + 1)) 0 (lastFirst m) with h | h
  · exact ⟨g, h _⟩
  rcases m with _ | m
  · refine ⟨g, homotopic_of_eq (GenLoop.ext _ _ fun y => congrArg (E.suspendLoop g) ?_)⟩
    exact funext fun i => congrArg y (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨flipLoop 0 g, (h _).trans ?_⟩
  have e : E.suspendLoop (flipLoop 0 g) = flipLoop 1 (E.suspendLoop g) :=
    GenLoop.ext _ _ fun y => by
      simp only [Spectrum.suspendLoop_apply, reparam_apply, flipCoord, ContinuousMap.coe_mk]
      rw [Function.update_of_ne (by simp : (0 : Fin (m + 2)) ≠ 1)]
      congr 3
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [Fin.tail]
      · have hne : l.succ.succ ≠ (1 : Fin (m + 2)) := fun e => by simpa using Fin.ext_iff.1 e
        simp [Fin.tail, Function.update_of_ne hne]
  rw [e]
  exact (homotopic_flipLoop 0 1 _).trans (homotopic_of_eq (flipLoop_flipLoop 1 _))

namespace Spectrum

variable {E F : Spectrum}

/-- A map to the loops of a shift with maps back one stage later, from the first level on, one
composite the suspension and the other homotopic to the reversed one, is a stable equivalence. -/
theorem stableEquivalences_of_stageLift (φ : E ⟶ (F.shift 1).loop)
    (L : ∀ q, C(F.space (1 + (q + 1)), E.space (q + 1 + 1)))
    (hbase : ∀ q, L q (F.base (1 + (q + 1))) = E.base (q + 1 + 1))
    (hright : ∀ q x t, asPath (φ.app (q + 1 + 1) (L q x)) t = F.structureMap (1 + (q + 1)) (t, x))
    (H : ∀ q, C(I × I × E.space (q + 1), E.space (q + 1 + 1)))
    (H_zero : ∀ q t x, H q (0, t, x) = E.structureMap (q + 1) (σ t, x))
    (H_one : ∀ q t x, H q (1, t, x) = L q (asPath (φ.app (q + 1) x) t))
    (H_base : ∀ q r t x, t = 0 ∨ t = 1 ∨ x = E.base (q + 1) →
      H q (r, t, x) = E.base (q + 1 + 1)) :
    stableEquivalences φ := by
  let lift : ∀ {q m : ℕ}, Ω^ (Fin m) ((F.shift 1).space (q + 1)) ((F.shift 1).base (q + 1)) →
      Ω^ (Fin m) (E.space (q + 1 + 1)) (E.base (q + 1 + 1)) := fun {q m} g =>
    ⟨(L q).comp g.1, fun y hy => (congrArg (L q) (g.2 y hy)).trans (hbase q)⟩
  have hlift : ∀ {q m : ℕ}
      (g : Ω^ (Fin m) ((F.shift 1).space (q + 1)) ((F.shift 1).base (q + 1))),
      (F.shift 1).deloop (mapLoop φ (lift g)) =
        permLoop (lastFirst m) ((F.shift 1).suspendLoop g) := fun {q m} g => by
    refine GenLoop.ext _ _ fun y => ?_
    show asPath (φ.app (q + 1 + 1) (L q (g (Fin.init y)))) (y (Fin.last m)) =
      (F.shift 1).suspendLoop g (y ∘ lastFirst m)
    rw [comp_lastFirst, suspendLoop_apply, Fin.cons_zero, Fin.tail_cons]
    exact hright q _ _
  have hturn : ∀ {q m : ℕ} (f : Ω^ (Fin m) (E.space (q + 1)) (E.base (q + 1))),
      GenLoop.Homotopic (permLoop (lastFirst m) (flipLoop 0 (E.suspendLoop f)))
        (lift ((F.shift 1).deloop (mapLoop φ f))) := fun {q m} f => by
    have e0 : ∀ y : Fin (m + 1) → I,
        permLoop (lastFirst m) (flipLoop 0 (E.suspendLoop f)) y =
          E.structureMap (q + 1) (σ (y (Fin.last m)), f (Fin.init y)) := fun y => by
      show E.suspendLoop f (Function.update (y ∘ lastFirst m) 0 (σ ((y ∘ lastFirst m) 0))) = _
      rw [comp_lastFirst, Fin.update_cons_zero, Fin.cons_zero, suspendLoop_apply, Fin.cons_zero,
        Fin.tail_cons]
    have hi : Continuous fun p : I × (Fin (m + 1) → I) => Fin.init p.2 :=
      continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
    have hc : Continuous fun p : I × (Fin (m + 1) → I) =>
        H q (p.1, p.2 (Fin.last m), f (Fin.init p.2)) :=
      (map_continuous (H q)).comp (continuous_fst.prodMk
        (((continuous_apply _).comp continuous_snd).prodMk ((map_continuous f.1).comp hi)))
    refine ⟨⟨⟨⟨_, hc⟩, fun y => (H_zero q _ _).trans (e0 y).symm, fun y => H_one q _ _⟩,
      fun r y hy => ?_⟩⟩
    refine Eq.trans ?_ ((permLoop (lastFirst m) (flipLoop 0 (E.suspendLoop f))).2 y hy).symm
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
    · exact H_base q r _ _ (.inr (.inr (f.2 (Fin.init y) ⟨l, hi⟩)))
    · exact H_base q r _ _ (hi.imp id Or.inl)
  have hinj : ∀ {q m : ℕ} (f g : Ω^ (Fin m) (E.space (q + 1)) (E.base (q + 1))),
      GenLoop.Homotopic (mapLoop φ f) (mapLoop φ g) →
        GenLoop.Homotopic (E.suspendLoop f) (E.suspendLoop g) := fun {q m} f g h => by
    have hL : GenLoop.Homotopic (lift ((F.shift 1).deloop (mapLoop φ f)))
        (lift ((F.shift 1).deloop (mapLoop φ g))) :=
      Nonempty.map (fun K => K.compContinuousMap (L q)) (homotopic_deloop h)
    have h1 := ((hturn f).trans hL).trans (hturn g).symm
    have h2 := homotopic_reparam _ (flipCoord_mapsTo 0) (homotopic_reparam _
      (permCoord_mapsTo (lastFirst m).symm) h1)
    have e : ∀ u : Ω^ (Fin (m + 1)) (E.space (q + 1 + 1)) (E.base (q + 1 + 1)),
        flipLoop 0 (permLoop (lastFirst m).symm (permLoop (lastFirst m) (flipLoop 0 u))) = u :=
      fun u => GenLoop.ext _ _ fun y => by
        simp [flipCoord, permCoord, Function.comp_assoc]
    exact ((homotopic_of_eq (e _).symm).trans h2).trans (homotopic_of_eq (e _))
  intro k
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    obtain ⟨i, j, h⟩ := exists_areHomotopic_of_mk_eq
      (show StableHomotopyGroup.mk (a.map φ) = StableHomotopyGroup.mk (b.map φ) from hxy)
    replace h := h.suspendIter 1
    rw [← Representative.suspendIter_add, ← Representative.suspendIter_add,
      ← Representative.map_suspendIter, ← Representative.map_suspendIter] at h
    change StableHomotopyGroup.mk a = StableHomotopyGroup.mk b
    rw [← StableHomotopyGroup.mk_suspendIter (i + 1) a,
      ← StableHomotopyGroup.mk_suspendIter (j + 1) b]
    have hi := Representative.index_suspendIter (i + 1) a
    generalize a.suspendIter (i + 1) = A at hi h ⊢
    generalize b.suspendIter (j + 1) = B at h ⊢
    obtain ⟨nA, mA, hA, fA⟩ := A
    obtain ⟨nB, mB, hB, fB⟩ := B
    obtain ⟨n, m, hn, u, v, huv, ha, hb⟩ := h
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj ha
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj (eq_of_heq ha)
    obtain rfl : mapLoop φ fA = u := congrArg PSigma.snd (eq_of_heq ha)
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj hb
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj (eq_of_heq hb)
    obtain rfl : mapLoop φ fB = v := congrArg PSigma.snd (eq_of_heq hb)
    obtain ⟨q, rfl⟩ : ∃ q, nB = q + 1 := ⟨a.index + i, hi⟩
    refine (Quot.sound (Step.suspend _)).trans ?_
    refine Eq.trans ?_ (Quot.sound (Step.suspend _)).symm
    exact Quot.sound (Step.homotopic _ (hinj fA fB huv))
  · generalize hd : (F.shift 1).loopHomotopyEquiv k z = d
    obtain ⟨b⟩ := d
    rw [show Quot.mk ((F.shift 1).Step (k + 1)) b = StableHomotopyGroup.mk b from rfl,
      show StableHomotopyGroup.mk b = StableHomotopyGroup.mk b.suspend from
        Quot.sound (Step.suspend b)] at hd
    have hi : b.suspend.index = b.index + 1 := rfl
    generalize b.suspend = b' at hi hd
    obtain ⟨n, m, hm, g⟩ := b'
    obtain rfl : n = b.index + 1 := hi
    obtain ⟨g', hg⟩ := exists_homotopic_permLoop_suspendLoop g
    refine ⟨StableHomotopyGroup.mk
      ⟨b.index + 1 + 1, m, by push_cast at hm ⊢; omega, lift g'⟩,
      ((F.shift 1).loopHomotopyEquiv k).injective ?_⟩
    rw [hd]
    refine Eq.trans (Quot.sound (Step.homotopic
      (show ((m + 1 : ℕ) : ℤ) = (b.index + 1 + 1 : ℕ) + (k + 1) by push_cast at hm ⊢; omega)
      ((homotopic_of_eq (hlift g')).trans hg))) ?_
    exact (Quot.sound (Step.suspend
      (⟨b.index + 1, m, hm, g⟩ : (F.shift 1).Representative (k + 1)))).symm

end Spectrum

end StableHomotopy

end Canon

end
