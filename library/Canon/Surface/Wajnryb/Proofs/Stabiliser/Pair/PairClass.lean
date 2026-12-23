/-
The words of the pair modulo the pushes.
-/
import Canon.Surface.Wajnryb.Proofs.Push.CurveInjective
import Canon.Surface.Wajnryb.Proofs.Push.PairPush

/-!
# The pair modulo the pushes

The generators of the pair cover those of the stabiliser of the first curve one genus lower.  The
turn carried along the tail takes the place of the turn: it differs from it by words that keep the
first curve, which normalise the pushes up to the first twist.

## Main definitions

* `Surface.Wajnryb.cutPairGroup`: the stabiliser one genus lower.
* `Surface.Wajnryb.turnTail`: the turn carried along the tail.

## Main results

* `Surface.Wajnryb.cutPairGroup_le_map`
* `Surface.Wajnryb.Relations.exists_turnTail_eq`, `Surface.Wajnryb.Relations.turnTail_conj_mem`
-/

namespace Surface.Wajnryb

/-- The twists, in genus `h`, about curves missing the first and the turn of it; the lantern twist
needs three holes. -/
def cutPairSet {T : Type*} [Group T] (h : ℕ) (a : ℕ → T) : Set T :=
  {a 1, a 0, otherWord a, flipWord a} ∪ a '' Set.Icc 3 (2 * h) ∪
    {z | 3 ≤ h ∧ z = lanternWord a 0}

/-- The group they generate. -/
def cutPairGroup {T : Type*} [Group T] (h : ℕ) (a : ℕ → T) : Subgroup T :=
  Subgroup.closure (cutPairSet h a)

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G}

/-- The words of the pair cover the stabiliser one genus lower. -/
theorem cutPairGroup_le_map (hg : 3 ≤ g) {T : Type*} [Group T] (θ : curveGroup g x →* T)
    {a : ℕ → T} (ha : ∀ i ≤ 2 * (g - 1), θ (cutMember g x i) = a i) :
    cutPairGroup (g - 1) a ≤ ((pairGroup g x).subgroupOf (curveGroup g x)).map θ := by
  set w := cutMember g x
  have hw : ∀ i ≤ 2 * (g - 1), (w i : G) = cutFamily x i := fun i hi => by
    simp [w, cutMember, hi]
  have small : ∀ i ≤ 4, θ (w i) = a i ∧ (w i : G) = cutFamily x i := fun i hi =>
    ⟨ha i (by omega), hw i (by omega)⟩
  have mem : ∀ {e : curveGroup g x}, (e : G) ∈ pairSet g x →
      θ e ∈ ((pairGroup g x).subgroupOf (curveGroup g x)).map θ := fun h =>
    Subgroup.mem_map_of_mem θ (Subgroup.mem_subgroupOf.2 (Subgroup.subset_closure h))
  rw [cutPairGroup, Subgroup.closure_le]
  rintro _ (((rfl | rfl | rfl | rfl) | ⟨i, ⟨hi, hi'⟩, rfl⟩) | ⟨h3, rfl⟩)
  · rw [← ha 1 (by omega)]
    exact mem (by simp [hw 1 (by omega), cutFamily, pairSet])
  · rw [← ha 0 (by omega)]
    exact mem (by simp [hw 0 (by omega), pairSet])
  · have e : θ (otherWord w) = otherWord a := by
      simp [otherWord, otherMover, map_mul, map_inv, small]
    rw [← e]
    refine mem ?_
    have e' : ((otherWord w : curveGroup g x) : G) = otherWord (cutFamily x) := by
      simp [otherWord, otherMover, small]
    simp [e', pairSet]
  · have e : θ (flipWord w) = flipWord a := by simp [flipWord, map_mul, small]
    rw [← e]
    refine mem ?_
    have e' : ((flipWord w : curveGroup g x) : G) = flipWord (cutFamily x) := by
      simp [flipWord, small]
    simp [e', pairSet]
  · rw [← ha i hi']
    exact mem (.inl (.inr ⟨i + 2, ⟨by omega, by omega⟩, by rw [hw i hi', cutFamily_of_pos (by omega)]⟩))
  · have big : ∀ i ≤ 5, θ (w i) = a i ∧ (w i : G) = cutFamily x i := fun i hi =>
      ⟨ha i (by omega), hw i (by omega)⟩
    have e : θ (lanternWord w 0) = lanternWord a 0 := by
      simp [lanternWord, shiftMover, skipMover, map_mul, map_inv, big]
    rw [← e]
    refine mem (.inr ⟨by omega, ?_⟩)
    simp [lanternWord, shiftMover, skipMover, big]

variable (g x) in
/-- The turn carried along the tail, which fixes both curves. -/
def turnTail : G := tailWord g x * flipWord x * (tailWord g x)⁻¹

/-- It fixes the first curve. -/
theorem turnTail_mem_curveGroup : turnTail g x ∈ curveGroup g x :=
  mul_mem (mul_mem (keepGroup_le_curveGroup tailWord_mem_keepGroup) flipWord_mem_curveGroup)
    (inv_mem (keepGroup_le_curveGroup tailWord_mem_keepGroup))

namespace Relations

variable (R : Relations g x)
include R

/-- It differs from the turn by a word keeping the curve, on either side. -/
theorem turnTail_flipWord_mem :
    turnTail g x * (flipWord x)⁻¹ ∈ keepGroup g x ∧
      (turnTail g x)⁻¹ * flipWord x ∈ keepGroup g x := by
  have hT := tailWord_mem_keepGroup (g := g) (x := x)
  constructor
  · rw [show turnTail g x * (flipWord x)⁻¹ = tailWord g x *
      (flipWord x * (tailWord g x)⁻¹ * (flipWord x)⁻¹) by simp [turnTail, mul_assoc]]
    exact mul_mem hT (R.flipWord_conj_mem (inv_mem hT)).1
  · rw [show (turnTail g x)⁻¹ * flipWord x = tailWord g x *
      ((flipWord x)⁻¹ * (tailWord g x)⁻¹ * flipWord x) by simp [turnTail, mul_assoc]]
    exact mul_mem hT (R.flipWord_conj_mem (inv_mem hT)).2

variable (hP : ∀ u ∈ keepGroup g x, ∀ n ∈ pushGroup g x,
    u * n * u⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1))
include hP

/-- An element of the kernel of the pushes as a push, a push turned along the tail and a power of
the first twist. -/
theorem exists_turnTail_eq {u : G} (hu : u ∈ pushKernel g x) :
    ∃ n ∈ pushGroup g x, ∃ m ∈ pushGroup g x, ∃ k : ℤ,
      u = n * (turnTail g x * m * (turnTail g x)⁻¹) * x 1 ^ k := by
  obtain ⟨n, hn, m, hm, k, rfl⟩ := R.exists_eq_of_mem_pushKernel hP hu
  obtain ⟨m', hm', j, e⟩ := R.exists_eq_of_mem_sup (hP _ R.turnTail_flipWord_mem.2 m hm)
  refine ⟨n, hn, m', hm', j + k, ?_⟩
  set F := turnTail g x
  have hz : Commute (x 1 ^ j) F⁻¹ :=
    ((R.commute_one_curveGroup turnTail_mem_curveGroup).inv_right).zpow_left j
  calc n * (flipWord x * m * (flipWord x)⁻¹) * x 1 ^ k
      = n * (F * (F⁻¹ * flipWord x * m * (F⁻¹ * flipWord x)⁻¹) * F⁻¹) * x 1 ^ k := by group
    _ = n * (F * m' * (x 1 ^ j * F⁻¹)) * x 1 ^ k := by rw [e]; group
    _ = n * (F * m' * (F⁻¹ * x 1 ^ j)) * x 1 ^ k := by rw [hz.eq]
    _ = _ := by group

/-- If the turn fixes the push `b r`, then turned along the tail the pushes of the conjugates of
`r` are pushes, up to the first twist. -/
theorem turnTail_conj_mem {P : Type*} [Group P] (b : P →* G) (hb : b.range ≤ pushGroup g x)
    {r : P} (hr : Commute (flipWord x) (b r)) {v : P} (hv : v ∈ Subgroup.normalClosure {r}) :
    turnTail g x * b v * (turnTail g x)⁻¹ ∈ pushGroup g x ⊔ Subgroup.zpowers (x 1) := by
  set N := pushGroup g x ⊔ Subgroup.zpowers (x 1)
  set e := turnTail g x * (flipWord x)⁻¹
  have he : e ∈ keepGroup g x := R.turnTail_flipWord_mem.1
  have hF : turnTail g x = e * flipWord x := by simp [e]
  let J : Subgroup P := (N.comap (MulAut.conj (turnTail g x)).toMonoidHom).comap b
  have hJ : J.Normal := ⟨fun c hc p => by
    have hk : e * (flipWord x * b p * (flipWord x)⁻¹) * e⁻¹ ∈ keepGroup g x :=
      mul_mem (mul_mem he (R.flipWord_conj_mem (pushGroup_le_keepGroup (hb ⟨p, rfl⟩))).1)
        (inv_mem he)
    have hc' : turnTail g x * b c * (turnTail g x)⁻¹ ∈ N := hc
    show turnTail g x * b (p * c * p⁻¹) * (turnTail g x)⁻¹ ∈ N
    rw [show turnTail g x * b (p * c * p⁻¹) * (turnTail g x)⁻¹ =
      e * (flipWord x * b p * (flipWord x)⁻¹) * e⁻¹ *
        (turnTail g x * b c * (turnTail g x)⁻¹) *
          (e * (flipWord x * b p * (flipWord x)⁻¹) * e⁻¹)⁻¹ by
      rw [hF, map_mul, map_mul, map_inv]; group]
    exact R.conj_mem_sup hP hk hc'⟩
  refine Subgroup.normalClosure_le_normal (N := J) (Set.singleton_subset_iff.2 ?_) hv
  show turnTail g x * b r * (turnTail g x)⁻¹ ∈ N
  rw [hF, show e * flipWord x * b r * (e * flipWord x)⁻¹ =
    e * (flipWord x * b r * (flipWord x)⁻¹) * e⁻¹ by group, hr.eq, mul_inv_cancel_right]
  exact R.conj_mem_sup hP he (Subgroup.mem_sup_left (hb ⟨r, rfl⟩))

end Relations

end Surface.Wajnryb
