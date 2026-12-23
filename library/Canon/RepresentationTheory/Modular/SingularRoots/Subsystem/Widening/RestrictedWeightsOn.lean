import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem

open RootPairing

namespace RestrictedWeightsOnWidening

/-- `ℤˣ = {1, -1}`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

/-- `unitsScale c hc u = c u`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

/-- The root of `sl2` indexed by `u` is `2u`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp [sl2]

/-- The coroot `u^∨ = u` of `sl2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma sl2_coroot (u : ℤˣ) : sl2.coroot u = u := by simp [sl2]

/-- `⟨x, u^∨⟩ = x u` in `sl2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp [sl2]

/-- The base `{α}`, `α = 2`, of `sl2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)

/-- `α` is positive for `sl2Base`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- The instance, fact (1): for `SL₂`, `p = 5` and `S = {α}`, `3 ∈ X^π` (`0 ≤ ⟨3, α^∨⟩ = 3 < 5`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem three_mem_restrictedWeightsOn_sl2_single :
    (3 : ℤ) ∈ sl2Base.restrictedWeightsOn 5 {1} := by
  intro α hα _ _
  rw [Set.mem_singleton_iff] at hα
  subst hα
  rw [sl2_coroot', Units.val_one]
  norm_num

/-- The instance, fact (1), second half: for `SL₂`, `p = 5` and `S = {α}`, `7 ∉ X^π`: `α` is a
simple root of
`S` (`2 ≠ 2 + 2`) and `⟨7, α^∨⟩ = 7 ≥ 5`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem seven_not_mem_restrictedWeightsOn_sl2_single :
    (7 : ℤ) ∉ sl2Base.restrictedWeightsOn 5 {1} := by
  intro h
  have h1 := h 1 (Set.mem_singleton 1) sl2Base_isPos_one (by
    rintro ⟨β, hβ, γ, hγ, -, -, hr⟩
    rw [Set.mem_singleton_iff] at hβ hγ
    subst hβ hγ
    rw [sl2_root, Units.val_one] at hr
    norm_num at hr)
  rw [sl2_coroot', Units.val_one] at h1
  norm_num at h1

/-- The dropped assumption fails, fact (2): `S = {α}` is `R_π` (`sl2.singularRoots 5 π`) for no
commutative ring `A` and no `π : Y → A`: with `x = π(α^∨)`, `π((-α)^∨) = -x` and
`(-x)^5 - (-x) = -(x^5 - x)`, so `-α ∈ R_π` whenever `α ∈ R_π`. In particular it is `R_π` for no
field `F` that is a `B`-algebra, the source's setting.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §5.17, unnumbered, p. 57 (pdf p. 60).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem sl2_singularRoots_ne_single (A : Type) [CommRing A] (π : ℤ →+ A) :
    sl2.singularRoots 5 π ≠ {1} := by
  intro h
  have h1 : (1 : ℤˣ) ∈ sl2.singularRoots 5 π := by rw [h]; exact Set.mem_singleton 1
  have hneg : (-1 : ℤˣ) ∈ sl2.singularRoots 5 π := by
    simp only [RootPairing.singularRoots, Set.mem_ofPred_eq, sl2_coroot, Units.val_one,
      Units.val_neg, map_neg] at h1 ⊢
    rwa [show (-π 1) ^ 5 - -π 1 = -(π 1 ^ 5 - π 1) by ring, IsUnit.neg_iff]
  rw [h, Set.mem_singleton_iff] at hneg
  exact absurd hneg (by decide)

end RestrictedWeightsOnWidening
