/-
The turn of the first curve acts on the words that keep it and on the pushes.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Lantern
import Canon.Surface.Wajnryb.Proofs.Push.Groups
import Canon.Surface.Wajnryb.Proofs.Push.PushWord
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# The turn and the pushes

The turn `f` of the first curve commutes with the twist about it and normalises the words that
keep the curve with its direction. If these words normalise the pushes up to powers of the first
twist and `(x₁ x₂) ^ 6` is a push times such a power, then the pushes, their conjugates by `f` and
the powers of the first twist form a normal subgroup of the group of the first curve, modulo
which `f` is central.

## Main definitions

* `Surface.Wajnryb.pushGroup`: the group of the pushes.
* `Surface.Wajnryb.pushKernel`: the pushes, those turned round and the first twist.

## Main statements

* `Surface.Wajnryb.Relations.flipWord_conj_mem`: the turn normalises the words keeping the curve.
* `Surface.Wajnryb.Relations.mem_or_mul_mem_keepGroup`: they have index at most two.
* `Surface.Wajnryb.Relations.conj_mem_pushKernel`, `Surface.Wajnryb.Relations.flipWord_central`.
* `Surface.Wajnryb.Relations.exists_eq_of_mem_pushKernel`: the form of its elements.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] (g : ℕ) (x : ℕ → G)

/-- The group of the pushes along the chain from the third curve on. -/
def pushGroup : Subgroup G := Subgroup.closure (pushWord x '' Set.Iio (2 * (g - 1)))

/-- The pushes, the pushes turned round and the powers of the first twist. -/
def pushKernel : Subgroup G :=
  pushGroup g x ⊔ (pushGroup g x).map (MulAut.conj (flipWord x)).toMonoidHom ⊔
    Subgroup.zpowers (x 1)

variable {g x}

private theorem braid_turn_two :
    let a : BraidGroup 3 := BraidGroup.σ 0
    let b : BraidGroup 3 := BraidGroup.σ 1
    b * a * a * b * (a * a) = (a * b) ^ 3 ∧ b * a * a * b * a = a * (b * a * a * b) := by
  constructor <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

/-- The first push keeps the curve, and so do all of them. -/
theorem pushGroup_le_keepGroup : pushGroup g x ≤ keepGroup g x := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk' : k < 2 * (g - 1) := hk
  clear hk
  induction k with
  | zero => exact mul_mem (mem_keepGroup le_rfl (by omega)) (inv_mem zero_mem_keepGroup)
  | succ k ih =>
    have h1 : x (k + 3) * x (k + 4) ∈ keepGroup g x :=
      mul_mem (mem_keepGroup (by omega) (by omega)) (mem_keepGroup (by omega) (by omega))
    exact mul_mem (mul_mem h1 (ih (by omega))) (inv_mem h1)

namespace Relations

variable (R : Relations g x)
include R

/-- The turn commutes with the first twist, and its square is `(x₁ x₂) ^ 6 x₁ ^ (-4)`. -/
theorem flipWord_one :
    Commute (flipWord x) (x 1) ∧
      flipWord x * flipWord x * (x 1 * x 1 * (x 1 * x 1)) = (x 1 * x 2) ^ 6 := by
  have := R.three_le
  set φ := R.chainHom 0 2 (by omega) with hφ
  obtain ⟨h1, h2⟩ := braid_turn_two
  have e1 := congrArg φ h1
  have e2 := congrArg φ h2
  simp [hφ, map_mul, map_pow, chainHom_σ] at e1 e2
  have hc : Commute (flipWord x) (x 1) := by
    simpa [Commute, SemiconjBy, flipWord, ← mul_assoc] using e2
  have e1' : flipWord x * (x 1 * x 1) = (x 1 * x 2) ^ 3 := by
    simpa [flipWord, ← mul_assoc] using e1
  refine ⟨hc, ?_⟩
  rw [pow_add (x 1 * x 2) 3 3, ← e1']
  calc flipWord x * flipWord x * (x 1 * x 1 * (x 1 * x 1))
      = flipWord x * (flipWord x * (x 1 * x 1)) * (x 1 * x 1) := by group
    _ = flipWord x * (x 1 * x 1 * flipWord x) * (x 1 * x 1) := by rw [(hc.mul_right hc).eq]
    _ = _ := by group

/-- The turn commutes with the members of the chain from the fourth on and with the circle. -/
theorem commute_flipWord {i : ℕ} (hi : i = 0 ∨ i = 1 ∨ 4 ≤ i) (hig : i ≤ 2 * g) :
    Commute (flipWord x) (x i) := by
  have := R.three_le
  rcases hi with rfl | rfl | hi
  · have h1 := (R.comm_zero 1 le_rfl (by omega) (by omega)).symm
    have h2 := (R.comm_zero 2 (by omega) (by omega) (by omega)).symm
    exact ((h2.mul_left h1).mul_left h1).mul_left h2
  · exact R.flipWord_one.1
  · have h1 := R.comm 1 i le_rfl (by omega) hig
    have h2 := R.comm 2 i (by omega) (by omega) hig
    exact ((h2.mul_left h1).mul_left h1).mul_left h2

/-- The turn commutes with the other circle and with the twist round three holes. -/
theorem commute_flipWord_circles :
    Commute (flipWord x) (otherWord x) ∧ Commute (flipWord x) (lanternWord x 2) := by
  have := R.three_le
  have h1 := (R.commute_otherWord (i := 1) le_rfl (by omega) (by omega)).symm
  have h2 := (R.commute_otherWord (i := 2) (by omega) (by omega) (by omega)).symm
  have e1 := R.commute_widen (i := 1) (.inl (by omega)) (by omega)
  have e2 := R.commute_widen (i := 2) (.inl (by omega)) (by omega)
  exact ⟨((h2.mul_left h1).mul_left h1).mul_left h2,
    ((e2.mul_left e1).mul_left e1).mul_left e2⟩

/-- The twist round three holes keeps the curve. -/
theorem lanternWord_two_mem_keepGroup :
    lanternWord x 2 ∈ keepGroup g x := by
  have := R.three_le
  have h : lanternWord x 2 =
      (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) := by
    rw [R.lantern]; group
  rw [h]
  exact mul_mem (inv_mem (mul_mem (mul_mem one_mem_keepGroup (mem_keepGroup le_rfl (by omega)))
      (mem_keepGroup (by omega) (by omega))))
    (mul_mem (mul_mem zero_mem_keepGroup (lanternWord_one_mem_keepGroup this))
      lanternWord_zero_mem_keepGroup)

/-- The third twist turned round keeps the curve. -/
theorem flipWord_conj_three :
    flipWord x * x 3 * (flipWord x)⁻¹ ∈ keepGroup g x ∧
      (flipWord x)⁻¹ * x 3 * flipWord x ∈ keepGroup g x := by
  have := R.three_le
  have hj : otherMover x = x 4 * x 3 * flipWord x * x 3 * x 4 := by
    simp [otherMover, flipWord, mul_assoc]
  set f := flipWord x
  have h4 : Commute f (x 4) := R.commute_flipWord (.inr (.inr le_rfl)) (by omega)
  have h0 : Commute f (x 0) := R.commute_flipWord (.inl rfl) (by omega)
  have h30 : Commute (x 3) (x 0) := (R.comm_zero 3 (by omega) (by omega) (by omega)).symm
  have hb : x 3 * x 4 * x 3 = x 4 * x 3 * x 4 := R.braid 3 (by omega) (by omega)
  have hb0 := conj_eq_inv_conj_of_braid R.braid_zero.symm
  have hb0' : (x 4)⁻¹ * x 0 * x 4 = x 0 * x 4 * (x 0)⁻¹ :=
    (conj_eq_inv_conj_of_braid R.braid_zero).symm
  have m3 : x 3 ∈ keepGroup g x := mem_keepGroup le_rfl (by omega)
  have m4 : x 4 ∈ keepGroup g x := mem_keepGroup (by omega) (by omega)
  have m0 : x 0 ∈ keepGroup g x := zero_mem_keepGroup
  have mz : otherWord x ∈ keepGroup g x := otherWord_mem_keepGroup
  have key : ∀ c : G, Commute c (x 4) →
      c * x 3 * c⁻¹ * x 4 * (c * x 3 * c⁻¹)⁻¹ ∈ keepGroup g x →
        c * x 3 * c⁻¹ ∈ keepGroup g x := fun c hc h => by
    have e := braid_conj hb c
    rw [show c * x 4 * c⁻¹ = x 4 by rw [hc.eq, mul_inv_cancel_right]] at e
    rw [conj_eq_inv_conj_of_braid e] at h
    simpa [mul_assoc] using mul_mem (mul_mem m4 h) (inv_mem m4)
  have fix : ∀ {c y : G}, Commute c y → c * y * c⁻¹ = y := fun hc => by
    rw [hc.eq, mul_inv_cancel_right]
  constructor
  · refine key f h4 ?_
    have e : x 0 * ((x 3)⁻¹ * (x 4)⁻¹ * otherWord x * x 4 * x 3) * (x 0)⁻¹ =
        f * x 3 * f⁻¹ * x 4 * (f * x 3 * f⁻¹)⁻¹ :=
      calc _ = x 0 * (f * (x 3 * (x 4 * x 0 * (x 4)⁻¹) * (x 3)⁻¹) * f⁻¹) * (x 0)⁻¹ := by
            rw [otherWord, hj]; group
        _ = x 0 * (f * (x 3 * (x 0)⁻¹ * x 4 * (x 3 * (x 0)⁻¹)⁻¹) * f⁻¹) * (x 0)⁻¹ := by
            rw [hb0]; group
        _ = (x 0 * f * (x 0)⁻¹) * (x 3 * x 4 * (x 3)⁻¹) * (x 0 * f * (x 0)⁻¹)⁻¹ := by
            rw [h30.inv_right.eq]; group
        _ = f * x 3 * (f⁻¹ * x 4 * f) * (x 3)⁻¹ * f⁻¹ := by
            rw [fix h0.symm, mul_assoc f⁻¹, ← h4.eq]; group
        _ = _ := by group
    rw [← e]
    exact mul_mem (mul_mem m0 (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem m3) (inv_mem m4)) mz)
      m4) m3)) (inv_mem m0)
  · suffices h : x 4 * (f⁻¹ * x 3 * f) * (x 4)⁻¹ ∈ keepGroup g x by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem m4) h) m4
    have hz : (otherMover x)⁻¹ * x 0 * otherMover x = otherWord x := by
      rw [← R.otherMover_conj_otherWord]; group
    have e : (x 0)⁻¹ * (x 3 * x 4 * otherWord x * (x 4)⁻¹ * (x 3)⁻¹) * x 0 =
        (f⁻¹ * x 3 * f)⁻¹ * x 4 * (f⁻¹ * x 3 * f) :=
      calc _ = (x 0)⁻¹ * (f⁻¹ * ((x 3)⁻¹ * ((x 4)⁻¹ * x 0 * x 4) * x 3) * f) * x 0 := by
            rw [← hz, hj]; group
        _ = (x 0)⁻¹ * (f⁻¹ * (((x 3)⁻¹ * x 0) * x 4 * ((x 3)⁻¹ * x 0)⁻¹) * f) * x 0 := by
            rw [hb0']; group
        _ = ((x 0)⁻¹ * f⁻¹ * x 0) * ((x 3)⁻¹ * x 4 * x 3) * ((x 0)⁻¹ * f⁻¹ * x 0)⁻¹ := by
            rw [h30.inv_left.eq]; group
        _ = f⁻¹ * (x 3)⁻¹ * (f * x 4 * f⁻¹) * x 3 * f := by
            rw [show (x 0)⁻¹ * f⁻¹ * x 0 = f⁻¹ by
              rw [mul_assoc, h0.inv_left.eq, inv_mul_cancel_left], fix h4]; group
        _ = _ := by group
    have hbY := braid_conj hb f⁻¹
    rw [inv_inv, show f⁻¹ * x 4 * f = x 4 by rw [mul_assoc, ← h4.eq, inv_mul_cancel_left]] at hbY
    have hY : (f⁻¹ * x 3 * f)⁻¹ * x 4 * (f⁻¹ * x 3 * f) = x 4 * (f⁻¹ * x 3 * f) * (x 4)⁻¹ :=
      (conj_eq_inv_conj_of_braid hbY.symm).symm
    rw [← hY, ← e]
    exact mul_mem (mul_mem (inv_mem m0) (mul_mem (mul_mem (mul_mem (mul_mem m3 m4) mz)
      (inv_mem m4)) (inv_mem m3))) m0

omit R in
/-- An element of the group of the first curve that keeps the curve with its conjugates by the
turn. -/
private theorem mem_of_commute {y : G} (hy : y ∈ keepGroup g x) (hc : Commute (flipWord x) y) :
    y ∈ keepGroup g x ⊓ (keepGroup g x).comap (MulAut.conj (flipWord x)).toMonoidHom ⊓
      (keepGroup g x).comap (MulAut.conj (flipWord x)⁻¹).toMonoidHom := by
  refine ⟨⟨hy, ?_⟩, ?_⟩
  · show flipWord x * y * (flipWord x)⁻¹ ∈ keepGroup g x
    rwa [hc.eq, mul_inv_cancel_right]
  · show (flipWord x)⁻¹ * y * (flipWord x)⁻¹⁻¹ ∈ keepGroup g x
    rwa [hc.inv_left.eq, mul_inv_cancel_right]

/-- A subgroup containing the third twist, the circle, the later twists, the other circle and
the twist round three holes contains every word that keeps the curve. -/
theorem keepGroup_le_of {H : Subgroup G} (h1 : x 1 ∈ H) (h0 : x 0 ∈ H) (hz : otherWord x ∈ H)
    (hi : ∀ i, 3 ≤ i → i ≤ 2 * g → x i ∈ H) (h2 : lanternWord x 2 ∈ H) :
    keepGroup g x ≤ H := by
  have := R.three_le
  have hs : skipMover x ∈ H :=
    mul_mem (mul_mem (mul_mem (hi 4 (by omega) (by omega)) (hi 5 (by omega) (by omega)))
      (hi 3 le_rfl (by omega))) (hi 4 (by omega) (by omega))
  have he1 : lanternWord x 1 ∈ H := by
    simpa [lanternWord] using mul_mem (mul_mem hs h0) (inv_mem hs)
  have he0 : lanternWord x 0 ∈ H := by
    have h : lanternWord x 0 =
        (x 0 * lanternWord x 1)⁻¹ * (x 1 * x 3 * x 5 * lanternWord x 2) := by
      rw [← R.lantern]; group
    rw [h]
    exact mul_mem (inv_mem (mul_mem h0 he1)) (mul_mem (mul_mem (mul_mem h1 (hi 3 le_rfl
      (by omega))) (hi 5 (by omega) (by omega))) h2)
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ((rfl | rfl | rfl | rfl) | ⟨i, ⟨h3, h4⟩, rfl⟩)
  exacts [h1, h0, hz, he0, hi i h3 h4]

/-- **The turn normalises the words keeping the curve.** -/
theorem flipWord_conj_mem {u : G} (hu : u ∈ keepGroup g x) :
    flipWord x * u * (flipWord x)⁻¹ ∈ keepGroup g x ∧
      (flipWord x)⁻¹ * u * flipWord x ∈ keepGroup g x := by
  have := R.three_le
  suffices keepGroup g x ≤
      keepGroup g x ⊓ (keepGroup g x).comap (MulAut.conj (flipWord x)).toMonoidHom ⊓
        (keepGroup g x).comap (MulAut.conj (flipWord x)⁻¹).toMonoidHom by
    obtain ⟨⟨-, h1⟩, h2⟩ := this hu
    exact ⟨h1, by simpa using h2⟩
  refine R.keepGroup_le_of (mem_of_commute one_mem_keepGroup R.flipWord_one.1)
    (mem_of_commute zero_mem_keepGroup (R.commute_flipWord (.inl rfl) (by omega)))
    (mem_of_commute otherWord_mem_keepGroup R.commute_flipWord_circles.1) (fun i hi hig => ?_)
    (mem_of_commute R.lanternWord_two_mem_keepGroup R.commute_flipWord_circles.2)
  rcases eq_or_ne i 3 with rfl | h3
  · obtain ⟨e1, e2⟩ := R.flipWord_conj_three
    exact ⟨⟨mem_keepGroup le_rfl hig, e1⟩, by simpa using e2⟩
  · exact mem_of_commute (mem_keepGroup hi hig) (R.commute_flipWord (.inr (.inr (by omega))) hig)

/-- The first twist commutes with the group of the first curve. -/
theorem commute_one_curveGroup {u : G} (hu : u ∈ curveGroup g x) : Commute (x 1) u := by
  have := R.three_le
  have h : keepGroup g x ≤ Subgroup.centralizer {x 1} :=
    R.keepGroup_le_of (Subgroup.mem_centralizer_singleton_iff.2 rfl)
      (Subgroup.mem_centralizer_singleton_iff.2
        (R.comm_zero 1 le_rfl (by omega) (by omega)).symm.eq.symm)
      (Subgroup.mem_centralizer_singleton_iff.2
        (R.commute_otherWord le_rfl (by omega) (by omega)).eq)
      (fun i hi hig => Subgroup.mem_centralizer_singleton_iff.2
        (R.comm 1 i le_rfl (by omega) hig).symm.eq)
      (Subgroup.mem_centralizer_singleton_iff.2
        (R.commute_widen (i := 1) (.inl (by omega)) (by omega)).symm.eq)
  induction hu using Subgroup.closure_induction with
  | one => exact Commute.one_right _
  | mul _ _ _ _ ha hb => exact ha.mul_right hb
  | inv _ _ ha => exact ha.inv_right
  | mem a ha =>
    rcases ha with rfl | ha
    · exact R.flipWord_one.1.symm
    · exact (Subgroup.mem_centralizer_singleton_iff.1 (h (Subgroup.subset_closure ha))).symm

/-- With `(x₁ x₂) ^ 6` among them, the words keeping the curve contain the square of the turn. -/
theorem flipWord_sq_mem {H : Subgroup G} (hD : (x 1 * x 2) ^ 6 ∈ H) (h1 : x 1 ∈ H) :
    flipWord x * flipWord x ∈ H := by
  have e : flipWord x * flipWord x = (x 1 * x 2) ^ 6 * (x 1 * x 1 * (x 1 * x 1))⁻¹ := by
    rw [← R.flipWord_one.2, mul_inv_cancel_right]
  rw [e]
  exact mul_mem hD (inv_mem (mul_mem (mul_mem h1 h1) (mul_mem h1 h1)))

/-- **The words keeping the direction have index at most two** in the group of the first curve. -/
theorem mem_or_mul_mem_keepGroup (hD : (x 1 * x 2) ^ 6 ∈ keepGroup g x) {u : G}
    (hu : u ∈ curveGroup g x) :
    u ∈ keepGroup g x ∨ u * (flipWord x)⁻¹ ∈ keepGroup g x := by
  have hs := R.flipWord_sq_mem hD one_mem_keepGroup
  induction hu using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact .inr (by simp [one_mem])
    · exact .inl (Subgroup.subset_closure ha)
  | one => exact .inl (one_mem _)
  | mul a b _ _ ha hb =>
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact .inl (mul_mem ha hb)
    · exact .inr (by simpa [mul_assoc] using mul_mem ha hb)
    · exact .inr (by simpa [mul_assoc] using mul_mem ha (R.flipWord_conj_mem hb).1)
    · refine .inl ?_
      have := mul_mem (mul_mem ha (R.flipWord_conj_mem hb).1) hs
      simpa [mul_assoc] using this
  | inv a _ ha =>
    rcases ha with ha | ha
    · exact .inl (inv_mem ha)
    · refine .inr ?_
      have := mul_mem (R.flipWord_conj_mem (inv_mem ha)).2 (inv_mem hs)
      simpa [mul_assoc] using this

/-- The pushes, turned round or not, and the first twist keep the curve. -/
theorem pushKernel_le_keepGroup : pushKernel g x ≤ keepGroup g x := by
  refine sup_le (sup_le pushGroup_le_keepGroup ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    exact (R.flipWord_conj_mem (pushGroup_le_keepGroup hn)).1
  · exact Subgroup.zpowers_le.2 one_mem_keepGroup

omit R in
/-- The generators of the kernel of the pushes. -/
theorem mem_pushKernel {n : G} (hn : n ∈ pushGroup g x) :
    n ∈ pushKernel g x ∧ flipWord x * n * (flipWord x)⁻¹ ∈ pushKernel g x :=
  ⟨Subgroup.mem_sup_left (Subgroup.mem_sup_left hn),
    Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨n, hn, rfl⟩)⟩

omit R in
/-- The first twist lies in the kernel of the pushes. -/
theorem one_mem_pushKernel : x 1 ∈ pushKernel g x :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

variable (hP : ∀ u ∈ keepGroup g x, ∀ n ∈ pushGroup g x,
    u * n * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1))
  (hD : (x 1 * x 2) ^ 6 ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1))

omit R in
/-- The pushes and the first twist keep the curve. -/
theorem pushGroup_sup_le_keepGroup :
    pushGroup g x ⊔ Subgroup.zpowers (x 1) ≤ keepGroup g x :=
  sup_le pushGroup_le_keepGroup (Subgroup.zpowers_le.2 one_mem_keepGroup)

omit R in
/-- The kernel of the pushes contains the pushes and the first twist. -/
theorem pushGroup_sup_le_pushKernel :
    pushGroup g x ⊔ Subgroup.zpowers (x 1) ≤ pushKernel g x :=
  sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- A product of pushes and powers of the first twist, the powers collected. -/
theorem exists_eq_of_mem_sup {u : G} (hu : u ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    ∃ n ∈ pushGroup g x, ∃ k : ℤ, u = n * x 1 ^ k := by
  have comm : ∀ n ∈ pushGroup g x, ∀ k : ℤ, Commute (x 1 ^ k) n := fun n hn k =>
    (R.commute_one_curveGroup
      (keepGroup_le_curveGroup (pushGroup_le_keepGroup hn))).zpow_left k
  let S : Subgroup G :=
    { carrier := {u | ∃ n ∈ pushGroup g x, ∃ k : ℤ, u = n * x 1 ^ k}
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, hn, k, rfl⟩ ⟨m, hm, l, rfl⟩
        refine ⟨n * m, mul_mem hn hm, k + l, ?_⟩
        rw [zpow_add, mul_assoc n, ← mul_assoc (x 1 ^ k), (comm m hm k).eq]; group
      inv_mem' := by
        rintro _ ⟨n, hn, k, rfl⟩
        refine ⟨n⁻¹, inv_mem hn, -k, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, (comm _ (inv_mem hn) _).eq] }
  exact (sup_le (fun n hn => ⟨n, hn, 0, by simp⟩)
    (Subgroup.zpowers_le.2 ⟨1, one_mem _, 1, by simp⟩) :
      pushGroup g x ⊔ Subgroup.zpowers (x 1) ≤ S) hu

include hP

/-- The words keeping the curve normalise the pushes with the first twist. -/
theorem conj_mem_sup {u n : G} (hu : u ∈ keepGroup g x)
    (hn : n ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1)) :
    u * n * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) := by
  obtain ⟨m, hm, k, rfl⟩ := R.exists_eq_of_mem_sup hn
  have hz : Commute (x 1 ^ k) u⁻¹ :=
    ((R.commute_one_curveGroup (keepGroup_le_curveGroup hu)).inv_right).zpow_left k
  rw [show u * (m * x 1 ^ k) * u⁻¹ = u * m * u⁻¹ * x 1 ^ k by
    rw [← mul_assoc u, mul_assoc (u * m), hz.eq, ← mul_assoc]]
  exact mul_mem (hP u hu m hm)
    (Subgroup.zpow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) k)

/-- Turned pushes are normalised by the words keeping the curve, up to the first twist. -/
theorem conj_flip_pushGroup {u n : G} (hu : u ∈ keepGroup g x) (hn : n ∈ pushGroup g x) :
    ∃ m ∈ pushGroup g x, ∃ k : ℤ, u * (flipWord x * n * (flipWord x)⁻¹) * u⁻¹ =
      flipWord x * m * (flipWord x)⁻¹ * x 1 ^ k := by
  obtain ⟨m, hm, k, e⟩ := R.exists_eq_of_mem_sup (hP _ (R.flipWord_conj_mem hu).2 n hn)
  refine ⟨m, hm, k, ?_⟩
  have hz : Commute (x 1 ^ k) (flipWord x)⁻¹ := (R.flipWord_one.1.symm.inv_right).zpow_left k
  set f := flipWord x
  calc u * (f * n * f⁻¹) * u⁻¹ = f * (f⁻¹ * u * f * n * (f⁻¹ * u * f)⁻¹) * f⁻¹ := by group
    _ = f * m * (x 1 ^ k * f⁻¹) := by rw [e]; group
    _ = f * m * f⁻¹ * x 1 ^ k := by rw [hz.eq]; group

/-- **The form of the elements of the kernel of the pushes.** -/
theorem exists_eq_of_mem_pushKernel {u : G} (hu : u ∈ pushKernel g x) :
    ∃ n ∈ pushGroup g x, ∃ m ∈ pushGroup g x, ∃ k : ℤ,
      u = n * (flipWord x * m * (flipWord x)⁻¹) * x 1 ^ k := by
  set f := flipWord x
  let S : Subgroup G :=
    { carrier := {u | ∃ n ∈ pushGroup g x, ∃ m ∈ pushGroup g x, ∃ k : ℤ,
        u = n * (f * m * f⁻¹) * x 1 ^ k}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, hn, m, hm, k, rfl⟩ ⟨n', hn', m', hm', k', rfl⟩
        have hk := (R.flipWord_conj_mem (pushGroup_le_keepGroup hm)).1
        have hz : Commute (x 1 ^ k) (n' * (f * m' * f⁻¹)) :=
          (R.commute_one_curveGroup (keepGroup_le_curveGroup (mul_mem (pushGroup_le_keepGroup hn')
            (R.flipWord_conj_mem (pushGroup_le_keepGroup hm')).1))).zpow_left k
        obtain ⟨c, hc, j, e⟩ := R.exists_eq_of_mem_sup (hP _ hk n' hn')
        have hj : Commute (x 1 ^ j) (f * m * f⁻¹) :=
          (R.commute_one_curveGroup (keepGroup_le_curveGroup hk)).zpow_left j
        have hj' : Commute (x 1 ^ j) (f * m' * f⁻¹) :=
          (R.commute_one_curveGroup (keepGroup_le_curveGroup
            (R.flipWord_conj_mem (pushGroup_le_keepGroup hm')).1)).zpow_left j
        refine ⟨n * c, mul_mem hn hc, m * m', mul_mem hm hm', j + (k + k'), ?_⟩
        calc n * (f * m * f⁻¹) * x 1 ^ k * (n' * (f * m' * f⁻¹) * x 1 ^ k')
            = n * (f * m * f⁻¹) * (x 1 ^ k * (n' * (f * m' * f⁻¹))) * x 1 ^ k' := by group
          _ = n * (f * m * f⁻¹) * (n' * (f * m' * f⁻¹) * x 1 ^ k) * x 1 ^ k' := by rw [hz.eq]
          _ = n * (f * m * f⁻¹ * n' * (f * m * f⁻¹)⁻¹) * (f * m * f⁻¹) * (f * m' * f⁻¹) *
              x 1 ^ (k + k') := by group
          _ = n * c * (x 1 ^ j * (f * m * f⁻¹)) * (f * m' * f⁻¹) * x 1 ^ (k + k') := by
            rw [e]; group
          _ = n * c * (f * m * f⁻¹) * (x 1 ^ j * (f * m' * f⁻¹)) * x 1 ^ (k + k') := by
            rw [hj.eq]; group
          _ = n * c * (f * m * f⁻¹) * (f * m' * f⁻¹ * x 1 ^ j) * x 1 ^ (k + k') := by rw [hj'.eq]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨n, hn, m, hm, k, rfl⟩
        have hk := inv_mem (R.flipWord_conj_mem (pushGroup_le_keepGroup hm)).1
        have hz : Commute (x 1 ^ (-k)) ((f * m * f⁻¹)⁻¹ * n⁻¹) :=
          (R.commute_one_curveGroup (keepGroup_le_curveGroup (mul_mem hk
            (inv_mem (pushGroup_le_keepGroup hn))))).zpow_left _
        obtain ⟨c, hc, j, e⟩ := R.exists_eq_of_mem_sup (hP _ hk _ (inv_mem hn))
        have hj : Commute (x 1 ^ j) (f * m * f⁻¹)⁻¹ :=
          (R.commute_one_curveGroup (keepGroup_le_curveGroup hk)).zpow_left j
        refine ⟨c, hc, m⁻¹, inv_mem hm, j + -k, ?_⟩
        calc (n * (f * m * f⁻¹) * x 1 ^ k)⁻¹
            = x 1 ^ (-k) * ((f * m * f⁻¹)⁻¹ * n⁻¹) := by group
          _ = (f * m * f⁻¹)⁻¹ * n⁻¹ * x 1 ^ (-k) := hz.eq
          _ = (f * m * f⁻¹)⁻¹ * n⁻¹ * (f * m * f⁻¹)⁻¹⁻¹ * (f * m * f⁻¹)⁻¹ * x 1 ^ (-k) := by group
          _ = c * (x 1 ^ j * (f * m * f⁻¹)⁻¹) * x 1 ^ (-k) := by rw [e]; group
          _ = c * ((f * m * f⁻¹)⁻¹ * x 1 ^ j) * x 1 ^ (-k) := by rw [hj.eq]
          _ = _ := by group }
  suffices pushKernel g x ≤ S from this hu
  refine sup_le (sup_le (fun n hn => ?_) ?_) ?_
  · exact ⟨n, hn, 1, one_mem _, 0, by simp⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨1, one_mem _, m, hm, 0, by simp [f]⟩
  · exact Subgroup.zpowers_le.2 ⟨1, one_mem _, 1, one_mem _, 1, by simp⟩

include hD

/-- The group of the first curve normalises the kernel of the pushes. -/
theorem conj_mem_pushKernel {u n : G} (hu : u ∈ curveGroup g x) (hn : n ∈ pushKernel g x) :
    u * n * u⁻¹ ∈ pushKernel g x := by
  have hD' := pushGroup_sup_le_keepGroup hD
  have hs := R.flipWord_sq_mem hD' one_mem_keepGroup
  set f := flipWord x with hf
  have keep : ∀ u ∈ keepGroup g x, ∀ n ∈ pushKernel g x, u * n * u⁻¹ ∈ pushKernel g x := by
    intro u hu n hn
    obtain ⟨a, ha, b, hb, k, rfl⟩ := R.exists_eq_of_mem_pushKernel hP hn
    obtain ⟨m, hm, j, e⟩ := R.conj_flip_pushGroup hP hu hb
    have hz : Commute (x 1 ^ k) u⁻¹ :=
      ((R.commute_one_curveGroup (keepGroup_le_curveGroup hu)).inv_right).zpow_left k
    have h : u * (a * (f * b * f⁻¹) * x 1 ^ k) * u⁻¹ =
        u * a * u⁻¹ * (u * (f * b * f⁻¹) * u⁻¹) * x 1 ^ k := by
      rw [mul_assoc u, mul_assoc (a * (f * b * f⁻¹)), hz.eq]; group
    rw [h, e]
    exact mul_mem (mul_mem (pushGroup_sup_le_pushKernel (hP u hu a ha))
      (mul_mem (mem_pushKernel hm).2 (Subgroup.zpow_mem _ one_mem_pushKernel j)))
      (Subgroup.zpow_mem _ one_mem_pushKernel k)
  have turn : ∀ n ∈ pushKernel g x, f * n * f⁻¹ ∈ pushKernel g x := by
    intro n hn
    obtain ⟨a, ha, b, hb, k, rfl⟩ := R.exists_eq_of_mem_pushKernel hP hn
    have h : f * (a * (f * b * f⁻¹) * x 1 ^ k) * f⁻¹ =
        f * a * f⁻¹ * (f * f * b * (f * f)⁻¹) * x 1 ^ k := by
      have hz : Commute f⁻¹ (x 1 ^ k) := (R.flipWord_one.1.zpow_right k).inv_left
      rw [mul_assoc f, mul_assoc (a * (f * b * f⁻¹)), ← hz.eq]; group
    rw [h]
    exact mul_mem (mul_mem (mem_pushKernel ha).2 (pushGroup_sup_le_pushKernel (hP _ hs b hb)))
      (Subgroup.zpow_mem _ one_mem_pushKernel k)
  rcases R.mem_or_mul_mem_keepGroup hD' hu with h | h
  · exact keep u h n hn
  · have := keep _ h _ (turn n hn)
    simpa [mul_assoc, hf] using this

/-- **The turn is central modulo the kernel of the pushes.** -/
theorem flipWord_central {u : G} (hu : u ∈ curveGroup g x) :
    u * flipWord x * u⁻¹ * (flipWord x)⁻¹ ∈ pushKernel g x := by
  have := R.three_le
  set f := flipWord x with hf
  let T : Subgroup G :=
    { carrier := {u | u ∈ curveGroup g x ∧ u * f * u⁻¹ * f⁻¹ ∈ pushKernel g x}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have := mul_mem (R.conj_mem_pushKernel hP hD ha hb') ha'
        simpa [mul_assoc] using this
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨inv_mem ha, ?_⟩
        have := R.conj_mem_pushKernel hP hD (inv_mem ha) (inv_mem ha')
        simpa [mul_assoc] using this }
  suffices curveGroup g x ≤ T from (this hu).2
  have fixed : ∀ y ∈ keepGroup g x, Commute f y → y ∈ T := fun y hy hc =>
    ⟨keepGroup_le_curveGroup hy, by rw [← hc.eq]; simp⟩
  have hk : keepGroup g x ≤ T := by
    refine R.keepGroup_le_of (fixed _ one_mem_keepGroup R.flipWord_one.1)
      (fixed _ zero_mem_keepGroup (R.commute_flipWord (.inl rfl) (by omega)))
      (fixed _ otherWord_mem_keepGroup R.commute_flipWord_circles.1) (fun i hi hig => ?_)
      (fixed _ R.lanternWord_two_mem_keepGroup R.commute_flipWord_circles.2)
    rcases eq_or_ne i 3 with rfl | h3
    · refine ⟨keepGroup_le_curveGroup (mem_keepGroup le_rfl hig), ?_⟩
      have hp : x 3 * (x 0)⁻¹ ∈ pushGroup g x :=
        Subgroup.subset_closure ⟨0, show 0 < 2 * (g - 1) by omega, rfl⟩
      have h0 : Commute f (x 0) := R.commute_flipWord (.inl rfl) (by omega)
      have h : x 3 * f * (x 3)⁻¹ * f⁻¹ =
          x 3 * (x 0)⁻¹ * (f * (x 3 * (x 0)⁻¹)⁻¹ * f⁻¹) := by
        rw [show f * (x 3 * (x 0)⁻¹)⁻¹ * f⁻¹ = f * x 0 * (x 3)⁻¹ * f⁻¹ by group, h0.eq]
        group
      rw [h]
      exact mul_mem (mem_pushKernel hp).1 (mem_pushKernel (inv_mem hp)).2
    · exact fixed _ (mem_keepGroup hi hig) (R.commute_flipWord (.inr (.inr (by omega))) hig)
  refine (Subgroup.closure_le _).2 (Set.insert_subset ⟨flipWord_mem_curveGroup, by simp [hf]⟩ ?_)
  exact fun y hy => hk (Subgroup.subset_closure hy)

end Relations

end Surface.Wajnryb
