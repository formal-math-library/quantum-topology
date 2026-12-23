import Canon.Other.Proofs.Lemmas.StableHomotopy.AuxiliaryCoordinates
import Canon.Other.Proofs.Lemmas.StableHomotopy.ContractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.QuarterTurn
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereThom

/-!
# Adding a last coordinate to the source of the family of spheres

Adding a last coordinate to a point of the trivial Thom space is suspension followed by the rotation
of the auxiliary coordinates that moves the first one to the last place. So a map of the source to
the loops of the Thom spectrum of the trivial bundle that agrees with it up to homotopy is a stable
equivalence: it is injective as the rotation is invertible, and onto as the rotation is, after a
reflection of the coordinates that are not new, a quarter turn of a plane.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Matrix
open scoped unitInterval Topology
open Topology.Homotopy

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q r : ℕ}

/-- The matrix moving the first of the auxiliary coordinates to the last place. -/
def rotateMatrix (q : ℕ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).submatrix (finRotate (q + 1)) id

theorem transpose_rotateMatrix_mul (q : ℕ) : (rotateMatrix q)ᵀ * rotateMatrix q = 1 := by
  rw [rotateMatrix, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv _ _ _ (finRotate (q + 1)) _, Matrix.one_mul,
    Matrix.submatrix_id_id]

theorem transpose_transpose_rotateMatrix_mul (q : ℕ) :
    ((rotateMatrix q)ᵀ)ᵀ * (rotateMatrix q)ᵀ = 1 := by
  rw [Matrix.transpose_transpose, mul_eq_one_comm, transpose_rotateMatrix_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- A first coordinate rotated to the last place. -/
theorem auxVector_rotateMatrix (τ : ℝ) (w : Ambient ι q) :
    auxVector (rotateMatrix q) ((splitFirst q).symm (τ, w)) = (splitLast q).symm (τ, w) := by
  ext (k | k)
  · simp [auxVector, splitFirst, splitLast]
  · have e : ∀ v : Fin (q + 1) → ℝ, (rotateMatrix q *ᵥ v) k = v (finRotate (q + 1) k) := fun v => by
      simp [rotateMatrix, Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [auxVector, Sum.elim_inr, e]
    induction k using Fin.lastCases with
    | last => simp [splitFirst, splitLast]
    | cast j => simp [finRotate_apply, Fin.coeSucc_eq_succ, splitFirst, splitLast]

omit [Fintype ι] [DecidableEq ι] in
/-- Appending a coordinate to a vector is suspending and rotating. -/
theorem appendVector_eq_rotate (t : I) (v : OnePoint (Ambient ι q)) :
    appendVector q (t, v) = OnePoint.map (auxVector (rotateMatrix q)) (suspendVector q (t, v)) := by
  induction v using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse q t ∞ (.inr (.inr rfl)),
      appendVector_collapse q t ∞ (.inr (.inr rfl)), OnePoint.map_infty]
  | coe v =>
    rcases intervalChart_cases t with rfl | rfl | ⟨y, rfl⟩
    · rw [suspendVector_collapse q 0 _ (.inl rfl), appendVector_collapse q 0 _ (.inl rfl),
        OnePoint.map_infty]
    · rw [suspendVector_collapse q 1 _ (.inr (.inl rfl)),
        appendVector_collapse q 1 _ (.inr (.inl rfl)), OnePoint.map_infty]
    · rw [suspendVector_chart, appendVector_chart, OnePoint.map_some, auxVector_rotateMatrix]

/-- Appending a coordinate to a frame is raising and rotating. -/
theorem Frame.append_eq_rotate (f : Frame ι q) :
    f.append = auxFrame (rotateMatrix q) (transpose_rotateMatrix_mul q) f.raise := by
  refine Subtype.ext (funext fun i => ?_)
  have h : f.raise.1 i = (splitFirst q).symm (0, f.1 i) := rfl
  show f.append.1 i = auxVector (rotateMatrix q) (f.raise.1 i)
  rw [h, auxVector_rotateMatrix]
  rfl

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

/-- A class of the trivial Thom space moved by an isometry of the auxiliary coordinates. -/
def auxSphereClass (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) :
    C(Quotient (S.sphereSetoid q), Quotient (S.sphereSetoid r)) :=
  ⟨Quotient.map (fun a => (a.1, auxFrame M h a.2.1, OnePoint.map (auxVector M) a.2.2))
    (fun a b hab => by
      rcases hab with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
      · exact Or.inl ⟨by simp [ha], by simp [hb]⟩
      · exact Or.inr ⟨g, hg, Prod.ext rfl (Prod.ext (auxFrame_smul M h _ _).symm rfl)⟩),
    (continuous_fst.prodMk ((Continuous.subtype_mk (continuous_pi fun i =>
      continuous_auxVector.comp (continuous_const.prodMk (continuous_pi fun k =>
        (Frame.continuous_coord i k).comp (continuous_fst.comp continuous_snd)))) _).prodMk
      ((continuous_auxVector_onePoint h).comp
        (continuous_snd.comp continuous_snd)))).quotient_map' _⟩

theorem auxSphereClass_base (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) :
    S.auxSphereClass M h (S.sphereThom.base q) = S.sphereThom.base r :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

theorem auxSphereClass_auxSphereClass {M : Matrix (Fin r) (Fin q) ℝ}
    {N : Matrix (Fin q) (Fin p) ℝ} {L : Matrix (Fin r) (Fin p) ℝ} (hM : Mᵀ * M = 1)
    (hN : Nᵀ * N = 1) (hL : Lᵀ * L = 1) (e : M * N = L) (x : Quotient (S.sphereSetoid p)) :
    S.auxSphereClass M hM (S.auxSphereClass N hN x) = S.auxSphereClass L hL x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    subst e
    refine congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext
      (Subtype.ext (funext fun i => auxVector_auxVector _ _ _)) ?_))
    change OnePoint.map _ (OnePoint.map _ a.2.2) = OnePoint.map _ a.2.2
    induction a.2.2 using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg _ (auxVector_auxVector _ _ _)

theorem auxSphereClass_eq_self {M : Matrix (Fin q) (Fin q) ℝ} (hM : Mᵀ * M = 1) (e : M = 1)
    (x : Quotient (S.sphereSetoid q)) : S.auxSphereClass M hM x = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    subst e
    refine congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext
      (Subtype.ext (funext fun i => auxVector_one _)) ?_))
    change OnePoint.map _ a.2.2 = a.2.2
    induction a.2.2 using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg _ (auxVector_one _)

theorem suspendSphereClass_auxSphereClass (A : Matrix (Fin r) (Fin q) ℝ) (h : Aᵀ * A = 1)
    (h' : (succMatrix A)ᵀ * succMatrix A = 1) (t : I) (x : Quotient (S.sphereSetoid q)) :
    S.suspendSphereClass (t, S.auxSphereClass A h x) =
      S.auxSphereClass (succMatrix A) h' (S.suspendSphereClass (t, x)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    exact congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext (auxFrame_raise A h h' a.2.1).symm
      (map_auxVector_suspendVector A t a.2.2).symm))

/-- A continuous family of orthogonal matrices moves the classes continuously. -/
theorem continuous_auxSphereClass {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    {P : T → Matrix (Fin q) (Fin q) ℝ} (hP : Continuous P) (h : ∀ x, (P x)ᵀ * P x = 1) :
    Continuous fun a : T × Quotient (S.sphereSetoid q) =>
      S.auxSphereClass (P a.1) (h a.1) a.2 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right
    (g := fun a : T × Quotient (S.sphereSetoid q) => S.auxSphereClass (P a.1) (h a.1) a.2) ?_
  refine continuous_quotient_mk'.comp (f := fun a : T × D.SpherePoint q =>
    (a.2.1, auxFrame (P a.1) (h a.1) a.2.2.1, OnePoint.map (auxVector (P a.1)) a.2.2.2)) ?_
  have hv : Continuous fun a : T × Ambient ι q => auxVector (P a.1) a.2 :=
    continuous_auxVector.comp (f := fun a : T × Ambient ι q => (P a.1, a.2))
      ((hP.comp continuous_fst).prodMk continuous_snd)
  refine (continuous_fst.comp continuous_snd).prodMk
    (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) ?_)
  · exact hv.comp (f := fun a : T × D.SpherePoint q => (a.1, a.2.2.1.1 i))
      (continuous_fst.prodMk (continuous_pi fun k => (Frame.continuous_coord i k).comp
        ((continuous_fst.comp continuous_snd).comp continuous_snd)))
  · exact (continuous_onePointMap_of_dotProduct (F := fun x w => auxVector (P x) w) hv
      fun x w => auxVector_dotProduct (h x) w w).comp
        (f := fun a : T × D.SpherePoint q => (a.1, a.2.2.2))
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).comp continuous_snd))

/-- The class with the parameter of the interval as a new last coordinate. -/
def appendSphereClass (p : I × Quotient (S.sphereSetoid q)) :
    Quotient (S.sphereSetoid (q + 1)) :=
  S.auxSphereClass (rotateMatrix q) (transpose_rotateMatrix_mul q) (S.suspendSphereClass p)

theorem continuous_appendSphereClass : Continuous (S.appendSphereClass (q := q)) :=
  (map_continuous _).comp S.continuous_suspendSphereClass

/-- The point with a last coordinate that represents an appended class. -/
theorem appendSphereClass_mk (t : I) (a : D.SpherePoint q) :
    S.appendSphereClass (t, Quotient.mk _ a) =
      (Quotient.mk _ (a.1, a.2.1.append, appendVector q (t, a.2.2)) :
        Quotient (S.sphereSetoid (q + 1))) :=
  congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext (Frame.append_eq_rotate a.2.1).symm
    (appendVector_eq_rotate t a.2.2).symm))

/-- A loop with its last coordinate appended to the vectors. -/
def appendLoop {q m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))) :
    Ω^ (Fin (m + 1)) (S.sphereThom.space (q + 1)) (S.sphereThom.base (q + 1)) :=
  ⟨⟨fun y => S.appendSphereClass (y (Fin.last m), f (Fin.init y)),
    S.continuous_appendSphereClass.comp ((continuous_apply _).prodMk
      (f.1.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)))⟩,
    fun y ⟨i, hi⟩ => by
      refine (congrArg (S.auxSphereClass _ _) ?_).trans (S.auxSphereClass_base _ _)
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · exact S.sphereThom.structureMap_collapse q _ _ (.inr (.inr (f.2 _ ⟨l, hi⟩)))
      · exact S.sphereThom.structureMap_collapse q _ _ (hi.imp id Or.inl)⟩

/-- The appended loop is the rotated suspension with the first cube coordinate moved last. -/
theorem appendLoop_apply {m : ℕ}
    (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1)))
    (y : Fin (m + 1) → I) :
    S.appendLoop f y = S.auxSphereClass (rotateMatrix q) (transpose_rotateMatrix_mul q)
      (permLoop (lastFirst m) (S.sphereSource.suspendLoop f) y) := by
  show S.auxSphereClass _ _ (S.suspendSphereClass (y (Fin.last m), f (Fin.init y))) =
    S.auxSphereClass _ _ (S.sphereSource.suspendLoop f (y ∘ lastFirst m))
  rw [comp_lastFirst, Spectrum.suspendLoop_apply, Fin.cons_zero, Fin.tail_cons]
  rfl

/-- Loops whose appended loops are homotopic have homotopic suspensions. -/
theorem homotopic_suspendLoop_of_appendLoop {m : ℕ}
    {f f' : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))}
    (H : GenLoop.Homotopic (S.appendLoop f) (S.appendLoop f')) :
    GenLoop.Homotopic (S.sphereSource.suspendLoop f) (S.sphereSource.suspendLoop f') := by
  obtain ⟨H⟩ := H
  have hM := transpose_transpose_rotateMatrix_mul q
  let undo : C(Quotient (S.sphereSetoid (q + 1)), Quotient (S.sphereSetoid (q + 1))) :=
    S.auxSphereClass _ hM
  have key : ∀ g : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1)),
      ∀ y, undo (S.appendLoop g y) = permLoop (lastFirst m) (S.sphereSource.suspendLoop g) y :=
    fun g y => by
      rw [appendLoop_apply]
      exact (S.auxSphereClass_auxSphereClass _ _ (by simp :
        (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * 1 = 1)
        (transpose_rotateMatrix_mul q) _).trans (S.auxSphereClass_eq_self _ rfl _)
  have h1 : GenLoop.Homotopic (permLoop (lastFirst m) (S.sphereSource.suspendLoop f))
      (permLoop (lastFirst m) (S.sphereSource.suspendLoop f')) :=
    ⟨⟨⟨⟨fun p => undo (H p), (map_continuous undo).comp (map_continuous H)⟩,
      fun y => (congrArg undo (H.apply_zero y)).trans (key f y),
      fun y => (congrArg undo (H.apply_one y)).trans (key f' y)⟩,
      fun t y hy => (congrArg undo (H.eq_fst t hy)).trans (key f y)⟩⟩
  have e : ∀ L : Ω^ (Fin (m + 1)) (S.sphereSource.space (q + 1 + 1))
      (S.sphereSource.base (q + 1 + 1)),
      permLoop (lastFirst m).symm (permLoop (lastFirst m) L) = L := fun L =>
    GenLoop.ext _ _ fun y => by simp [permCoord, Function.comp_assoc]
  exact ((homotopic_of_eq (e _).symm).trans
    (homotopic_reparam _ (permCoord_mapsTo (lastFirst m).symm) h1)).trans (homotopic_of_eq (e _))

/-- After one suspension every loop of the Thom spectrum is an appended loop up to homotopy. -/
theorem exists_homotopic_appendLoop {m : ℕ}
    (L : Ω^ (Fin m) (S.sphereThom.space (p + 1)) (S.sphereThom.base (p + 1))) :
    ∃ f : Ω^ (Fin m) (S.sphereSource.space (p + 1 + 1)) (S.sphereSource.base (p + 1 + 1)),
      GenLoop.Homotopic (S.appendLoop f) (S.sphereThom.suspendLoop L) := by
  obtain ⟨g', hg⟩ := exists_homotopic_permLoop_suspendLoop L
  let last : Fin (p + 1 + 1) := Fin.last (p + 1)
  have hne : (0 : Fin (p + 1 + 1)) ≠ last := fun e => by
    have := congrArg Fin.val e
    simp [last] at this
  let turn : I → Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) ℝ :=
    fun s => planeTurn 0 last ((s : ℝ) * (Real.pi / 2))
  have hturn : ∀ s, (turn s)ᵀ * turn s = 1 := fun s =>
    (Matrix.mem_orthogonalGroup_iff' (Fin _) ℝ).1 (planeTurn_mem hne _)
  obtain ⟨A, hAA, hA', hT⟩ := exists_succMatrix_quarterTurn hne (finRotate (p + 1 + 1))
    ((Equiv.symm_apply_eq _).2 finRotate_last.symm)
  have hRB : rotateMatrix (p + 1) * succMatrix A = turn 1 := by
    simpa [rotateMatrix, turn] using hT
  let f : Ω^ (Fin m) (S.sphereSource.space (p + 1 + 1)) (S.sphereSource.base (p + 1 + 1)) :=
    ⟨(S.auxSphereClass A hAA).comp g'.1, fun y hy =>
      (congrArg (S.auxSphereClass A hAA) (g'.2 y hy)).trans (S.auxSphereClass_base A hAA)⟩
  refine ⟨f, GenLoop.Homotopic.trans ?_ hg⟩
  let L' := permLoop (lastFirst m) (S.sphereThom.suspendLoop g')
  have e1 : ∀ y : Fin (m + 1) → I,
      S.appendLoop f y = S.auxSphereClass (turn 1) (hturn 1) (L' y) := fun y => by
    change S.auxSphereClass _ _ (S.suspendSphereClass
        (y (Fin.last m), S.auxSphereClass A hAA (g' (Fin.init y)))) =
      S.auxSphereClass (turn 1) (hturn 1) (S.sphereThom.suspendLoop g' (y ∘ lastFirst m))
    rw [comp_lastFirst, Spectrum.suspendLoop_apply, Fin.cons_zero, Fin.tail_cons]
    exact (congrArg (S.auxSphereClass _ (transpose_rotateMatrix_mul (p + 1)))
      (S.suspendSphereClass_auxSphereClass A hAA hA' _ _)).trans
        (S.auxSphereClass_auxSphereClass _ _ _ hRB _)
  have hP : Continuous turn := by
    have : Continuous fun θ : ℝ => planeTurn (0 : Fin (p + 1 + 1)) last θ := by
      unfold planeTurn
      fun_prop
    exact this.comp (continuous_subtype_val.mul continuous_const)
  have hcont : Continuous fun z : I × (Fin (m + 1) → I) =>
      S.auxSphereClass (turn (unitInterval.symm z.1)) (hturn _) (L' z.2) :=
    (S.continuous_auxSphereClass (hP.comp unitInterval.continuous_symm)
      fun s => hturn (unitInterval.symm s)).comp
      (f := fun z : I × (Fin (m + 1) → I) => (z.1, L' z.2))
      (continuous_fst.prodMk ((map_continuous L'.1).comp continuous_snd))
  refine ⟨⟨⟨⟨_, hcont⟩, fun y => ?_, fun y => ?_⟩, fun s y hy => ?_⟩⟩
  · refine Eq.trans ?_ (e1 y).symm
    show S.auxSphereClass (turn (unitInterval.symm 0)) (hturn _) (L' y) =
      S.auxSphereClass (turn 1) (hturn 1) (L' y)
    congr 2; simp
  · show S.auxSphereClass (turn (unitInterval.symm 1)) (hturn _) (L' y) = L' y
    exact S.auxSphereClass_eq_self _ (by simp [turn, planeTurn_zero]) _
  · refine Eq.trans ?_ (e1 y).symm
    show S.auxSphereClass (turn (unitInterval.symm s)) (hturn _) (L' y) =
      S.auxSphereClass (turn 1) (hturn 1) (L' y)
    exact ((congrArg _ (L'.2 y hy)).trans (S.auxSphereClass_base _ _)).trans
      ((congrArg _ (L'.2 y hy)).trans (S.auxSphereClass_base _ _)).symm

/-- A map to the loops of the Thom spectrum that appends the last coordinate up to homotopy is a
stable equivalence. -/
theorem stableEquivalences_of_homotopic_appendLoop (g : S.sphereSource ⟶ S.sphereThom.loop)
    (h : ∀ (q m : ℕ)
      (f : Ω^ (Fin m) (S.sphereSource.space (q + 1)) (S.sphereSource.base (q + 1))),
      GenLoop.Homotopic (Spectrum.deloop S.sphereThom (Spectrum.mapLoop g f)) (S.appendLoop f)) :
    stableEquivalences g := by
  intro k
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    obtain ⟨i, j, H⟩ := Spectrum.exists_areHomotopic_of_mk_eq
      (show Spectrum.StableHomotopyGroup.mk (a.map g) =
        Spectrum.StableHomotopyGroup.mk (b.map g) from hxy)
    replace H := H.suspendIter 1
    rw [← Spectrum.Representative.suspendIter_add, ← Spectrum.Representative.suspendIter_add,
      ← Spectrum.Representative.map_suspendIter, ← Spectrum.Representative.map_suspendIter] at H
    change Spectrum.StableHomotopyGroup.mk a = Spectrum.StableHomotopyGroup.mk b
    rw [← Spectrum.StableHomotopyGroup.mk_suspendIter (i + 1) a,
      ← Spectrum.StableHomotopyGroup.mk_suspendIter (j + 1) b]
    have hi := Spectrum.Representative.index_suspendIter (i + 1) a
    generalize a.suspendIter (i + 1) = A at hi H ⊢
    generalize b.suspendIter (j + 1) = B at H ⊢
    obtain ⟨nA, mA, hA, fA⟩ := A
    obtain ⟨nB, mB, hB, fB⟩ := B
    obtain ⟨n, m, hn, u, v, huv, ha, hb⟩ := H
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj ha
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj (eq_of_heq ha)
    obtain rfl : Spectrum.mapLoop g fA = u := congrArg PSigma.snd (eq_of_heq ha)
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj hb
    obtain ⟨rfl, hb⟩ := Sigma.mk.inj (eq_of_heq hb)
    obtain rfl : Spectrum.mapLoop g fB = v := congrArg PSigma.snd (eq_of_heq hb)
    obtain ⟨q, rfl⟩ : ∃ q, nB = q + 1 := ⟨a.index + i, hi⟩
    have H' := ((h q _ fA).symm.trans (Spectrum.homotopic_deloop huv)).trans (h q _ fB)
    refine (Quot.sound (Spectrum.Step.suspend _)).trans ?_
    refine Eq.trans ?_ (Quot.sound (Spectrum.Step.suspend _)).symm
    exact Quot.sound (Spectrum.Step.homotopic _ (S.homotopic_suspendLoop_of_appendLoop H'))
  · generalize hd : S.sphereThom.loopHomotopyEquiv k z = d
    obtain ⟨b⟩ := d
    rw [show Quot.mk (S.sphereThom.Step (k + 1)) b = Spectrum.StableHomotopyGroup.mk b from rfl,
      show Spectrum.StableHomotopyGroup.mk b = Spectrum.StableHomotopyGroup.mk b.suspend from
        Quot.sound (Spectrum.Step.suspend b)] at hd
    have hi : b.suspend.index = b.index + 1 := rfl
    generalize b.suspend = b' at hi hd
    obtain ⟨n, m, hm, L⟩ := b'
    obtain rfl : n = b.index + 1 := hi
    obtain ⟨f, hf⟩ := S.exists_homotopic_appendLoop L
    refine ⟨Spectrum.StableHomotopyGroup.mk
      ⟨b.index + 1 + 1, m, by push_cast at hm ⊢; omega, f⟩,
      (S.sphereThom.loopHomotopyEquiv k).injective ?_⟩
    rw [hd]
    refine Eq.trans (Quot.sound (Spectrum.Step.homotopic
      (show ((m + 1 : ℕ) : ℤ) = (b.index + 1 + 1 : ℕ) + (k + 1) by push_cast at hm ⊢; omega)
      ((h (b.index + 1) m f).trans hf))) ?_
    exact (Quot.sound (Spectrum.Step.suspend
      (⟨b.index + 1, m, hm, L⟩ : S.sphereThom.Representative (k + 1)))).symm

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
