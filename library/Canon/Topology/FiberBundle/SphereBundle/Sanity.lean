import Canon.Topology.FiberBundle.SphereBundle

open Set Metric Bundle unitInterval CategoryTheory AlgebraicTopology OnePoint Topology Simplicial

noncomputable section

namespace SphereBundleSanity

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- A continuous `±1`-valued function on `I` takes the same value at both ends. -/
theorem pm_one_const {g : I → ℝ} (hg : Continuous g) (h : ∀ t, g t = 1 ∨ g t = -1) :
    g 1 = g 0 := by
  have key : ∀ a b : I, g a = 1 → g b = -1 → False := fun a b ha hb ↦ by
    obtain ⟨t, ht⟩ := intermediate_value_univ b a hg (show (0 : ℝ) ∈ Icc (g b) (g a) by
      rw [ha, hb]; constructor <;> norm_num)
    rcases h t with h' | h' <;> rw [ht] at h' <;> norm_num at h'
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  · rw [h0, h1]
  · exact (key 0 1 h0 h1).elim
  · exact (key 1 0 h1 h0).elim
  · rw [h0, h1]

section Clutching

variable {X : Type} [TopologicalSpace X] {G : Type} [Group G] [TopologicalSpace G]
  {F : Type} [TopologicalSpace F] [MulAction G F] (β : C(X, G))

/-- The point `(x, t, f)` of the lower half. -/
abbrev lower (x : X) (t : I) (f : F) : UnreducedSuspension.Clutching F β :=
  Quot.mk _ (.inr (.inl (x, t, f)))

/-- The point `(x, t, f)` of the upper half. -/
abbrev upper (x : X) (t : I) (f : F) : UnreducedSuspension.Clutching F β :=
  Quot.mk _ (.inr (.inr (x, t, f)))

/-- The point `f` of the south fibre. -/
abbrev southPt (f : F) : UnreducedSuspension.Clutching F β := Quot.mk _ (.inl (.inl f))

/-- The point `f` of the north fibre. -/
abbrev northPt (f : F) : UnreducedSuspension.Clutching F β := Quot.mk _ (.inl (.inr f))

/-- The lower half's segments are continuous. -/
theorem continuous_lower (x : X) (f : F) : Continuous fun t : I ↦ lower β x t f :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))))

/-- The upper half's segments are continuous. -/
theorem continuous_upper (x : X) (f : F) : Continuous fun t : I ↦ upper β x t f :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_inr.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))))

omit [TopologicalSpace F] in
/-- Over each point of the lower half the whole fibre `F` survives: `f ↦ (x, t, f)` is injective.
Catalogue: ht-con-clutching-construction. -/
theorem clutching_lower_injective (x : X) (t : I) :
    Function.Injective fun f : F ↦ lower β x t f := by
  intro f f' h
  let φ : UnreducedSuspension.Clutching F β → F := Quot.lift (Sum.elim (Sum.elim id id)
    (Sum.elim (fun p ↦ p.2.2) fun p ↦ if p.2.1 = 1 then p.2.2 else (β p.1)⁻¹ • p.2.2)) (by
      have h01 : (0 : I) ≠ 1 := fun h ↦ by simpa using congrArg Subtype.val h
      rintro _ _ (⟨x, f⟩ | ⟨x, f⟩ | ⟨x, f⟩)
      · rfl
      · simp [h01]
      · simp)
  exact congrArg φ h

omit [TopologicalSpace F] in
/-- For `X = ∅` (so `ΣX = S⁰`) the clutched space is the two pole fibres `F ⊔ F`.
Catalogue: ht-con-clutching-construction. -/
theorem clutching_empty_poles [IsEmpty X] (e : UnreducedSuspension.Clutching F β) :
    ∃ f : F, e = southPt β f ∨ e = northPt β f := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep e
  rcases a with (f | f) | (⟨x, _⟩ | ⟨x, _⟩)
  · exact ⟨f, Or.inl rfl⟩
  · exact ⟨f, Or.inr rfl⟩
  · exact isEmptyElim x
  · exact isEmptyElim x

/-- The clutching function `S⁰ → ℤˣ`, `false ↦ 1`, `true ↦ -1`. -/
def signClutch : C(Bool, ℤˣ) := ⟨fun b ↦ if b then -1 else 1, continuous_of_discreteTopology⟩

/-- Clutching `ℤˣ` over `ΣS⁰ = S¹` by `signClutch` gives the connected double cover: there is no
continuous `±1`-valued function on it restricting to `f ↦ f` on the south fibre.
Catalogue: ht-con-clutching-construction. -/
theorem clutching_sign_nontrivial :
    ¬ ∃ s : C(UnreducedSuspension.Clutching ℤˣ signClutch, ℝ),
      (∀ e, s e = 1 ∨ s e = -1) ∧ ∀ f : ℤˣ, s (southPt signClutch f) = ((f : ℤ) : ℝ) := by
  rintro ⟨s, hs, hS⟩
  have hN (x : Bool) (f : ℤˣ) :
      s (northPt signClutch (signClutch x • f)) = ((f : ℤ) : ℝ) := by
    have h1 := pm_one_const (g := fun t ↦ s (lower signClutch x t f))
      (s.continuous.comp (continuous_lower signClutch x f)) fun _ ↦ hs _
    have h2 := pm_one_const (g := fun t ↦ s (upper signClutch x t (signClutch x • f)))
      (s.continuous.comp (continuous_upper signClutch x _)) fun _ ↦ hs _
    beta_reduce at h1 h2
    have e0 : lower signClutch x 0 f = southPt signClutch f :=
      Quot.sound (UnreducedSuspension.ClutchingRel.south x f)
    have e1 : lower signClutch x 1 f = upper signClutch x 0 (signClutch x • f) :=
      Quot.sound (UnreducedSuspension.ClutchingRel.glue x f)
    have e2 : upper signClutch x 1 (signClutch x • f) = northPt signClutch (signClutch x • f) :=
      Quot.sound (UnreducedSuspension.ClutchingRel.north x _)
    rw [← e2, h2, ← e1, h1, e0, hS]
  have a := hN true 1
  have b := hN false (-1)
  simp [signClutch] at a b
  linarith

end Clutching

/-- The sphere `S⁰ ⊂ ℝ¹`. -/
abbrev S0 : Type := sphere (0 : ℝ¹) 1

/-- The disk `D¹ ⊂ ℝ¹`. -/
abbrev D1 : Type := closedBall (0 : ℝ¹) 1

/-- A homeomorphism `Z ≅ B × F` over `B` as a global trivialisation. -/
def trivOfHomeomorph {Z B F : Type} [TopologicalSpace Z] [TopologicalSpace B]
    [TopologicalSpace F] (p : Z → B) (h : Z ≃ₜ B × F) (hp : ∀ z, (h z).1 = p z) :
    Trivialization F p where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun z _ := by simp [hp]

/-- A unit vector of `ℝ¹` is `±1`. -/
theorem unit_real_pm (v : ℝ¹) (hv : ‖v‖ = 1) : v 0 = 1 ∨ v 0 = -1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
    Real.norm_eq_abs] at hv
  exact (abs_eq zero_le_one).1 hv

/-- If a `±1`-valued function separates the points of each fibre, every lift of every
loop ends at the identity, so it acts as the identity on `Hᵈ` of the fibre. -/
theorem orientable_clause_of_sign {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (d : ℕ)
    (p : C(E, B)) (c : C(E, ℝ)) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hinj : ∀ x y, p x = p y → c x = c y → x = y) (b : B) (γ : Path b b)
    (H : C(p ⁻¹' {b} × I, E)) (hH : ∀ x t, p (H (x, t)) = γ t) (h0 : ∀ x, H (x, 0) = x) :
    relativeSingularCohomologyMap (ULift.{0} ℤ) (ULift.{0} ℤ)
      (TopCat.ofHom (p.loopTransport γ H hH)) (A := ∅) (B := ∅) (mapsTo_empty _ _) d =
      LinearMap.id := by
  have hL : p.loopTransport γ H hH = ContinuousMap.id _ := by
    ext x
    refine hinj _ _ ?_ ?_
    · show p (H (x, 1)) = p x
      rw [hH, γ.target]
      exact (show p x = b from x.2).symm
    · have := pm_one_const (g := fun t ↦ c (H (x, t))) (by fun_prop) fun _ ↦ hc _
      beta_reduce at this
      rw [h0] at this
      exact this
  rw [hL]
  ext ⟨z, hz⟩
  simp [relativeSingularCohomologyMap]
  rfl

/-- The product bundle `B × S⁰ → B` is an orientable sphere bundle.
Catalogue: ht-def-orientable-sphere-bundle. -/
theorem prod_sphere_orientable (B : Type) [TopologicalSpace B] :
    (ContinuousMap.fst : C(B × S0, B)).IsOrientableSphereBundle 0 := by
  refine ⟨fun b ↦ ⟨trivOfHomeomorph _ (Homeomorph.refl _) fun _ ↦ rfl, mem_univ b⟩, ?_⟩
  intro b γ H hH h0
  exact orientable_clause_of_sign 0 _ ⟨fun x ↦ (x.2 : ℝ¹) 0, by fun_prop⟩
    (fun x ↦ unit_real_pm _ (norm_eq_of_mem_sphere x.2))
    (fun x y hxy hc ↦ Prod.ext hxy (Subtype.ext (PiLp.ext fun i ↦ by
      rw [Fin.fin_one_eq_zero i]; exact hc))) b γ H hH h0

/-- Degenerate case: over the empty base every map is an orientable sphere bundle.
Catalogue: ht-def-orientable-sphere-bundle. -/
theorem orientable_over_empty (E : Type) [TopologicalSpace E] (d : ℕ) (p : C(E, PEmpty.{1})) :
    p.IsOrientableSphereBundle d :=
  ⟨fun b ↦ b.elim, fun b ↦ b.elim⟩

/-- A continuous `±1`-valued function on a preconnected space is constant. -/
theorem pm_one_const' {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℝ}
    (hg : Continuous g) (h : ∀ t, g t = 1 ∨ g t = -1) (a b : X) : g a = g b := by
  have key : ∀ a b : X, g a = 1 → g b = -1 → False := fun a b ha hb ↦ by
    obtain ⟨t, ht⟩ := intermediate_value_univ b a hg (show (0 : ℝ) ∈ Icc (g b) (g a) by
      rw [ha, hb]; constructor <;> norm_num)
    rcases h t with h' | h' <;> rw [ht] at h' <;> norm_num at h'
  rcases h a with h0 | h0 <;> rcases h b with h1 | h1
  · rw [h0, h1]
  · exact (key a b h0 h1).elim
  · exact (key b a h1 h0).elim
  · rw [h0, h1]

/-- The double cover `z ↦ z²` of the circle. -/
abbrev sqCover : C(Circle, Circle) := ⟨fun z : Circle ↦ z ^ 2, by fun_prop⟩

/-- The points of the fibre of `z ↦ z²` over `1` are `±1`. -/
theorem sqCover_fiber (x : sqCover ⁻¹' {1}) : (x : ℂ) = 1 ∨ (x : ℂ) = -1 := by
  have hx : ((x : Circle) : ℂ) * (x : Circle) = 1 := by
    rw [← Circle.coe_mul, ← sq]; exact congrArg Subtype.val x.2
  exact mul_self_eq_one_iff.1 hx

/-- Non-instance: the connected double cover `z ↦ z²` of `S¹` is not an orientable `S⁰`-bundle.
Lifting the loop of degree one swaps the two points of the fibre over `1`, so `L_γ*` moves the
class of the `0`-cocycle that is `1` at `1` and `0` at `-1`.
Catalogue: ht-def-orientable-sphere-bundle. -/
theorem sq_not_orientable :
    ¬ (⟨fun z : Circle ↦ z ^ 2, by fun_prop⟩ : C(Circle, Circle)).IsOrientableSphereBundle 0 := by
  rintro ⟨-, h⟩
  let γ : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        rw [Set.Icc.coe_one, mul_one, Circle.exp_two_pi] }
  let H : C(sqCover ⁻¹' {1} × I, Circle) := ⟨fun q ↦ q.1 * Circle.exp (Real.pi * q.2), by fun_prop⟩
  have hH : ∀ x t, sqCover (H (x, t)) = γ t := fun x t ↦ by
    change (x * Circle.exp (Real.pi * t)) ^ 2 = Circle.exp (2 * Real.pi * t)
    rw [mul_pow, show (x : Circle) ^ 2 = 1 from x.2, one_mul, ← Circle.exp_nsmul, nsmul_eq_mul]
    push_cast; ring_nf
  have h0 : ∀ x, H (x, 0) = x := fun x ↦ by
    change (x : Circle) * Circle.exp (Real.pi * 0) = x
    rw [mul_zero, Circle.exp_zero, mul_one]
  have hmap := h 1 γ H hH h0
  let F := TopCat.of (sqCover ⁻¹' {1})
  let c : (TopCat.toSSet.obj F) _⦋0⦌ → ULift.{0} ℤ := fun s ↦
    ⟨if ((F.toSSetObjEquiv _ s default : sqCover ⁻¹' {1}) : ℂ) = 1 then 1 else 0⟩
  have hc : c ∈ relativeSingularCocycles (ULift.{0} ℤ) (ULift.{0} ℤ) F {∅} 0 := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.proj_apply, mem_singleton_iff, exists_eq_left]
      intro s hs
      exact absurd (hs (mem_range_self default)) (notMem_empty _)
    · rw [singularCocycles, LinearMap.mem_ker]
      funext t
      have : PreconnectedSpace (stdSimplex ℝ (Fin (SimplexCategory.len ⦋1⦌ + 1))) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
      have hconst : ∀ z, F.toSSetObjEquiv (Opposite.op ⦋1⦌) t z =
          F.toSSetObjEquiv (Opposite.op ⦋1⦌) t (stdSimplex.vertex 0) := fun z ↦ by
        have hre := pm_one_const' (g := fun z ↦
          (((show sqCover ⁻¹' {1} from F.toSSetObjEquiv (Opposite.op ⦋1⦌) t z) : Circle) : ℂ).re)
          (by fun_prop) (fun z ↦ by
            rcases sqCover_fiber (F.toSSetObjEquiv _ t z) with h | h <;> simp [h]) z
          (stdSimplex.vertex 0)
        refine Subtype.ext (Subtype.ext ?_)
        rcases sqCover_fiber (F.toSSetObjEquiv _ t z) with h1 | h1 <;>
          rcases sqCover_fiber (F.toSSetObjEquiv _ t (stdSimplex.vertex 0)) with h2 | h2 <;>
          simp only [h1, h2] at hre ⊢ <;> norm_num at hre
      simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
        Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply, Pi.zero_apply,
        c, TopCat.toSSetObjEquiv_naturality_apply, hconst]
      simp
  have key := LinearMap.congr_fun hmap (Submodule.Quotient.mk ⟨c, hc⟩)
  rw [LinearMap.id_apply] at key
  have h1 : (1 : Circle) ∈ sqCover ⁻¹' {1} := by simp
  let s₁ : (TopCat.toSSet.obj F) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm ⟨1, h1⟩
  let ev : relativeSingularCohomology (ULift.{0} ℤ) (ULift.{0} ℤ) F {∅} 0 →ₗ[ULift.{0} ℤ]
      ULift.{0} ℤ :=
    Submodule.liftQ _ ((LinearMap.proj s₁).comp (Submodule.subtype _)) fun x hx ↦ by
      have hx0 := Submodule.mem_comap.1 hx
      simp only [relativeSingularCoboundaries, Submodule.mem_bot, Submodule.coe_subtype] at hx0
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply, hx0, Pi.zero_apply]
  have := congrArg ev key
  change (⟨if (((1 : Circle) * Circle.exp (Real.pi * ((1 : I) : ℝ)) : Circle) : ℂ) = 1 then 1
    else 0⟩ : ULift.{0} ℤ) = ⟨if ((1 : Circle) : ℂ) = 1 then 1 else 0⟩ at this
  simp only [Set.Icc.coe_one, mul_one, one_mul, Circle.coe_exp, Complex.exp_pi_mul_I,
    Circle.coe_one] at this
  norm_num at this

/-- The boundary `B × S⁰` of `B × D¹`. -/
abbrev bdry (B : Type) [TopologicalSpace B] : Set (B × D1) := {x | ‖(x.2 : ℝ¹)‖ = 1}

/-- The boundary `B × S⁰ ⊂ B × D¹` is homeomorphic to `B × S⁰` over `B`. -/
def bdryHomeo (B : Type) [TopologicalSpace B] : bdry B ≃ₜ B × S0 where
  toFun x := (x.1.1, ⟨x.1.2, by rw [mem_sphere_iff_norm, sub_zero]; exact x.2⟩)
  invFun y := ⟨(y.1, ⟨y.2, sphere_subset_closedBall y.2.2⟩), norm_eq_of_mem_sphere y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product disk bundle `(B × D¹, B × S⁰) → B` is orientable.
Catalogue: ht-def-orientable-disk-bundle. -/
theorem prod_disk_orientable (B : Type) [TopologicalSpace B] :
    (ContinuousMap.fst : C(B × D1, B)).IsOrientableDiskBundle 0 (bdry B) := by
  refine ⟨fun b ↦ ⟨trivOfHomeomorph _ (Homeomorph.refl _) fun _ ↦ rfl, mem_univ b,
    fun x _ ↦ Iff.rfl⟩, fun b ↦ ⟨trivOfHomeomorph _ (bdryHomeo B) fun _ ↦ rfl, mem_univ b⟩, ?_⟩
  intro b γ H hH h0
  exact orientable_clause_of_sign 0 _ ⟨fun x ↦ ((x.1.2 : D1) : ℝ¹) 0, by fun_prop⟩
    (fun x ↦ unit_real_pm _ x.2)
    (fun x y hxy hc ↦ Subtype.ext (Prod.ext hxy (Subtype.ext (PiLp.ext fun i ↦ by
      rw [Fin.fin_one_eq_zero i]; exact hc)))) b γ H hH h0

/-- Degenerate case: over the empty base every pair `(E, E')` is an orientable disk bundle.
Catalogue: ht-def-orientable-disk-bundle. -/
theorem orientable_disk_over_empty (E : Type) [TopologicalSpace E] (d : ℕ)
    (p : C(E, PEmpty.{1})) (E' : Set E) : p.IsOrientableDiskBundle d E' :=
  ⟨fun b ↦ b.elim, fun b ↦ b.elim, fun b ↦ b.elim⟩

/-- Non-instance: over a nonempty base, `(B × Dᵈ⁺¹, ∅) → B` is not a disk bundle pair: the unit
sphere of each fibre must lie in `E'`.
Catalogue: ht-def-orientable-disk-bundle. -/
theorem not_disk_bundle_empty_boundary (B : Type) [TopologicalSpace B] [Nonempty B] (d : ℕ) :
    ¬ (ContinuousMap.fst :
      C(B × closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, B)).IsOrientableDiskBundle d ∅ := by
  rintro ⟨hD, -⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨e, hb, hE⟩ := hD b
  let v : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have ht : (b, v) ∈ e.target := e.mem_target.2 hb
  refine notMem_empty _ ((hE _ (e.toOpenPartialHomeomorph.map_target ht)).2 ?_)
  rw [e.apply_symm_apply ht]
  simp [v]

/-- `id* = id` on absolute cohomology. -/
theorem cohomologyMap_id (X : TopCat.{0}) (n : ℕ) :
    relativeSingularCohomologyMap (ULift.{0} ℤ) (ULift.{0} ℤ) (𝟙 X) (A := ∅) (B := ∅)
      (mapsTo_empty _ _) n = LinearMap.id := by
  ext ⟨c, hc⟩
  simp [relativeSingularCohomologyMap]
  rfl

/-- `(f ≫ g)* = f* ∘ g*` on absolute cohomology. -/
theorem cohomologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    relativeSingularCohomologyMap (ULift.{0} ℤ) (ULift.{0} ℤ) (f ≫ g) (A := ∅) (B := ∅)
      (mapsTo_empty _ _) n =
      relativeSingularCohomologyMap (ULift.{0} ℤ) (ULift.{0} ℤ) f (A := ∅) (B := ∅)
        (mapsTo_empty _ _) n ∘ₗ
      relativeSingularCohomologyMap (ULift.{0} ℤ) (ULift.{0} ℤ) g (A := ∅) (B := ∅)
        (mapsTo_empty _ _) n := by
  ext ⟨c, hc⟩
  simp [relativeSingularCohomologyMap]
  rfl

/-- Orientability of a sphere bundle passes along a homeomorphism over the base. -/
theorem orientable_of_homeomorph {E E₂ B : Type} [TopologicalSpace E] [TopologicalSpace E₂]
    [TopologicalSpace B] (d : ℕ) (p : C(E, B)) (q : C(E₂, B)) (φ : E ≃ₜ E₂)
    (hφ : ∀ x, q (φ x) = p x) (hp : p.IsOrientableSphereBundle d) :
    q.IsOrientableSphereBundle d := by
  have hq : ∀ y, p (φ.symm y) = q y := fun y ↦ by rw [← hφ, φ.apply_symm_apply]
  refine ⟨fun b ↦ ?_, fun b γ H hH h0 ↦ ?_⟩
  · obtain ⟨e, hb⟩ := hp.1 b
    have key : ∀ f : E₂ → B, f = p ∘ φ.symm →
        ∃ e : Trivialization (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) f, b ∈ e.baseSet := by
      rintro f rfl
      exact ⟨e.compHomeomorph φ.symm, hb⟩
    exact key q (funext fun y ↦ (hq y).symm)
  ·
    let ψ : C(p ⁻¹' {b}, q ⁻¹' {b}) :=
      ⟨fun x ↦ ⟨φ x, by simp only [mem_preimage, hφ]; exact x.2⟩, by fun_prop⟩
    let ψ' : C(q ⁻¹' {b}, p ⁻¹' {b}) :=
      ⟨fun y ↦ ⟨φ.symm y, by simp only [mem_preimage, hq]; exact y.2⟩, by fun_prop⟩
    let H' : C(p ⁻¹' {b} × I, E) :=
      ⟨fun z ↦ φ.symm (H (ψ z.1, z.2)), by fun_prop⟩
    have hH' : ∀ x t, p (H' (x, t)) = γ t := fun x t ↦ by
      change p (φ.symm _) = _
      rw [hq, hH]
    have h0' : ∀ x, H' (x, 0) = x := fun x ↦ by
      change φ.symm (H (ψ x, 0)) = x
      rw [h0]
      exact φ.symm_apply_apply x
    have hmap := hp.2 b γ H' hH' h0'
    have hL : TopCat.ofHom (q.loopTransport γ H hH) =
        TopCat.ofHom ψ' ≫ TopCat.ofHom (p.loopTransport γ H' hH') ≫ TopCat.ofHom ψ := by
      ext y
      change H (y, 1) = φ (φ.symm (H (ψ (ψ' y), 1)))
      rw [φ.apply_symm_apply]
      congr
      ext
      exact (φ.apply_symm_apply _).symm
    have hid : TopCat.ofHom ψ' ≫ TopCat.ofHom ψ = 𝟙 _ := by
      ext y
      exact φ.apply_symm_apply _
    rw [hL, cohomologyMap_comp, cohomologyMap_comp, hmap, LinearMap.id_comp,
      ← cohomologyMap_comp, hid, cohomologyMap_id]

/-- A choice `h_b(z)` of square root of `z ∈ S¹`, for `z ≠ -b`. -/
def halfRoot (b z : Circle) : Circle :=
  Circle.exp (Complex.arg b / 2) * Circle.exp (Complex.arg (z * b⁻¹ : Circle) / 2)

/-- `Circle.exp (a / 2) ^ 2 = Circle.exp a`. -/
theorem exp_half_sq (a : ℝ) : Circle.exp (a / 2) ^ 2 = Circle.exp a := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- `h_b(z)² = z`. -/
theorem halfRoot_sq (b z : Circle) : halfRoot b z ^ 2 = z := by
  rw [halfRoot, mul_pow, exp_half_sq, exp_half_sq, Circle.exp_arg, Circle.exp_arg,
    mul_comm z, ← mul_assoc, mul_inv_cancel, one_mul]

/-- `h_b` is continuous away from `-b`. -/
theorem continuousAt_halfRoot (b : Circle) {z : Circle} (hz : z ≠ -b) :
    ContinuousAt (halfRoot b) z := by
  have hs : ((z * b⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h ↦ hz ?_, Circle.coe_ne_zero _⟩
    have h1 := Circle.exp_arg (z * b⁻¹)
    have hpi : Circle.exp Real.pi = -1 :=
      Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])
    rw [h, hpi] at h1
    calc z = z * b⁻¹ * b := (inv_mul_cancel_right z b).symm
      _ = -b := by rw [← h1]; exact Circle.ext (by simp)
  have ha : ContinuousAt (fun z : Circle ↦ Complex.arg (z * b⁻¹ : Circle)) z :=
    (Complex.continuousAt_arg hs).comp (f := fun z : Circle ↦ ((z * b⁻¹ : Circle) : ℂ))
      (by fun_prop)
  unfold halfRoot
  fun_prop

/-- A complex number whose square is a nonnegative real is real. -/
theorem im_eq_zero_of_sq {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : w ^ 2 = r) : w.im = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  exact mul_self_eq_zero.1 (by nlinarith)

/-- The closed Möbius band `{(z, v) ∈ S¹ × ℂ : |v| ≤ 1, v² ∈ ℝ≥0·z}` over the circle. -/
abbrev Mobius : Type := {x : Circle × ℂ // ‖x.2‖ ≤ 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 ^ 2 = r * x.1}

/-- The projection `(z, v) ↦ z` of the Möbius band to the circle. -/
def mobiusProj : C(Mobius, Circle) := ⟨fun x ↦ x.1.1, by fun_prop⟩

/-- The boundary circle `|v| = 1` of the Möbius band. -/
abbrev mobiusBdry : Set Mobius := {x | ‖x.1.2‖ = 1}

/-- The unit vector of `ℝ¹`. -/
abbrev e1 : ℝ¹ := EuclideanSpace.single 0 1

/-- The fibre coordinate `v / h_b(z)` of a point of the Möbius band is real. -/
theorem im_fibreCoord (b : Circle) (x : Mobius) :
    (x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹ : ℂ).im = 0 := by
  obtain ⟨r, hr, hx⟩ := x.2.2
  refine im_eq_zero_of_sq hr ?_
  have hh : ((halfRoot b x.1.1 : ℂ)) ^ 2 = x.1.1 := by rw [← Circle.coe_pow, halfRoot_sq]
  rw [mul_pow, hx, inv_pow, hh, mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one]

/-- The norm of `t • e₁` is `|t|`. -/
theorem norm_smul_e1 (t : ℝ) : ‖t • e1‖ = |t| := by
  simp [norm_smul]

/-- The coordinate of `t • e₁` is `t`. -/
theorem smul_e1_apply (t : ℝ) : (t • e1 : ℝ¹) 0 = t := by
  simp

/-- The fibre coordinate `v / h_b(z)` equals its real part. -/
theorem ofReal_fibreCoord (b : Circle) (x : Mobius) :
    ((x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re : ℂ) = x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹ :=
  Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, im_fibreCoord])

/-- A point of the Möbius band is its fibre coordinate times `h_b(z)`. -/
theorem fibreCoord_mul (b : Circle) (x : Mobius) :
    ((x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re : ℂ) * halfRoot b x.1.1 = x.1.2 := by
  rw [ofReal_fibreCoord, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]

/-- The chart `(z, v) ↦ (z, v / h_b(z))` of the Möbius band. -/
def mobiusChart (b : Circle) (x : Mobius) : Circle × D1 :=
  (x.1.1, ⟨(x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re • e1, by
    rw [mem_closedBall_zero_iff, norm_smul_e1]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one]
    exact x.2.1⟩)

/-- The inverse chart `(z, t) ↦ (z, t h_b(z))`. -/
def mobiusChartInv (b : Circle) (y : Circle × D1) : Mobius :=
  ⟨(y.1, ((y.2 : ℝ¹) 0 : ℂ) * halfRoot b y.1), by
    refine ⟨?_, ((y.2 : ℝ¹) 0) ^ 2, sq_nonneg _, ?_⟩
    · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      have h := mem_closedBall_zero_iff.1 y.2.2
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    · rw [mul_pow, ← Circle.coe_pow, halfRoot_sq]
      push_cast
      ring⟩

/-- The chart is continuous away from the fibre over `-b`. -/
theorem continuousAt_mobiusChart (b : Circle) {x : Mobius} (hx : x.1.1 ≠ -b) :
    ContinuousAt (mobiusChart b) x := by
  have hh : ContinuousAt (fun x : Mobius ↦ ((halfRoot b x.1.1 : Circle) : ℂ)) x :=
    continuous_subtype_val.continuousAt.comp
      ((continuousAt_halfRoot b hx).comp (f := fun x : Mobius ↦ x.1.1) (by fun_prop))
  have hc : ContinuousAt (fun x : Mobius ↦ (x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re • e1) x :=
    (Complex.continuous_re.continuousAt.comp
      ((continuous_snd.comp continuous_subtype_val).continuousAt.mul
        (hh.inv₀ (Circle.coe_ne_zero _)))).smul continuousAt_const
  exact (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
    (ContinuousAt.codRestrict _ hc)

/-- The inverse chart is continuous away from the fibre over `-b`. -/
theorem continuousAt_mobiusChartInv (b : Circle) {y : Circle × D1} (hy : y.1 ≠ -b) :
    ContinuousAt (mobiusChartInv b) y := by
  have hh : ContinuousAt (fun y : Circle × D1 ↦ ((halfRoot b y.1 : Circle) : ℂ)) y :=
    continuous_subtype_val.continuousAt.comp
      ((continuousAt_halfRoot b hy).comp (f := fun y : Circle × D1 ↦ y.1) continuousAt_fst)
  have hr : Continuous fun y : Circle × D1 ↦ (((y.2 : ℝ¹) 0 : ℝ) : ℂ) := by fun_prop
  exact ContinuousAt.codRestrict _ (continuousAt_fst.prodMk (hr.continuousAt.mul hh))

/-- The disk-pair trivialisation of the Möbius band over `S¹ ∖ {-b}`,
`(z, v) ↦ (z, v / h_b(z))`. -/
def mobiusTriv (b : Circle) : Trivialization D1 mobiusProj where
  toFun := mobiusChart b
  invFun := mobiusChartInv b
  source := mobiusProj ⁻¹' {-b}ᶜ
  target := {-b}ᶜ ×ˢ univ
  map_source' _ hx := ⟨hx, mem_univ _⟩
  map_target' _ hy := hy.1
  left_inv' x _ := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (((x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re • e1 : ℝ¹) 0 : ℂ) * halfRoot b x.1.1 = x.1.2
    rw [smul_e1_apply, fibreCoord_mul]
  right_inv' y _ := by
    refine Prod.ext rfl (Subtype.ext (PiLp.ext fun i ↦ ?_))
    rw [Fin.fin_one_eq_zero i]
    change ((((y.2 : ℝ¹) 0 : ℂ) * halfRoot b y.1 * (halfRoot b y.1 : ℂ)⁻¹).re • e1 : ℝ¹) 0 =
      (y.2 : ℝ¹) 0
    rw [smul_e1_apply, mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one,
      Complex.ofReal_re]
  open_source := isOpen_compl_singleton.preimage mobiusProj.continuous
  open_target := isOpen_compl_singleton.prod isOpen_univ
  continuousOn_toFun := continuousOn_of_forall_continuousAt fun _ hx ↦
    continuousAt_mobiusChart b hx
  continuousOn_invFun := continuousOn_of_forall_continuousAt fun _ hy ↦
    continuousAt_mobiusChartInv b hy.1
  baseSet := {-b}ᶜ
  open_baseSet := isOpen_compl_singleton
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- On the boundary `|v| = 1` of the Möbius band, `v² = z`. -/
theorem sq_eq_of_mem_mobiusBdry {x : Mobius} (hx1 : ‖x.1.2‖ = 1) : x.1.2 ^ 2 = x.1.1 := by
  obtain ⟨⟨z, v⟩, hv, r, hr, hx⟩ := x
  change ‖v‖ = 1 at hx1
  have hr1 : r = 1 := by
    have := congrArg norm hx
    rw [norm_pow, hx1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr, one_pow] at this
    exact this.symm
  change v ^ 2 = z
  rw [hx, hr1, Complex.ofReal_one, one_mul]

/-- The boundary circle of the Möbius band is `z ↦ z²` over `S¹`: `(z, v) ↦ v`. -/
def mobiusBdryHomeo : mobiusBdry ≃ₜ Circle where
  toFun x := ⟨x.1.1.2, mem_sphere_zero_iff_norm.2 x.2⟩
  invFun w := ⟨⟨(w ^ 2, w), by
    refine ⟨(Circle.norm_coe w).le, 1, zero_le_one, ?_⟩
    rw [Complex.ofReal_one, one_mul, Circle.coe_pow]⟩, Circle.norm_coe w⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext (Circle.ext (sq_eq_of_mem_mobiusBdry x.2)) rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Möbius band with its boundary circle satisfies the disk-pair clause of
`IsOrientableDiskBundle` (so `mobius_not_orientable` fails for the orientability reason only). -/
theorem mobius_diskPair (b : Circle) : ∃ e : Trivialization D1 mobiusProj,
    b ∈ e.baseSet ∧ ∀ x ∈ e.source, x ∈ mobiusBdry ↔ ‖((e x).2 : ℝ¹)‖ = 1 := by
  refine ⟨mobiusTriv b, fun h ↦ Circle.neg_ne_self b h.symm, fun x _ ↦ ?_⟩
  change ‖x.1.2‖ = 1 ↔ ‖((x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re • e1 : ℝ¹)‖ = 1
  have hn : |(x.1.2 * (halfRoot b x.1.1 : ℂ)⁻¹).re| = ‖x.1.2‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_fibreCoord, norm_mul, norm_inv,
      Circle.norm_coe, inv_one, mul_one]
  rw [norm_smul_e1, hn]

/-- Non-instance: the closed Möbius band over the circle, with its boundary circle, is not an
orientable disk bundle (`d = 0`). Its boundary is the connected double cover `z ↦ z²` of `S¹`
(`mobiusBdryHomeo`), which is not an orientable `S⁰`-bundle (`sq_not_orientable`).
Catalogue: ht-def-orientable-disk-bundle. -/
theorem mobius_not_orientable : ¬ mobiusProj.IsOrientableDiskBundle 0 mobiusBdry := by
  rintro ⟨-, h⟩
  exact sq_not_orientable (orientable_of_homeomorph 0 (mobiusProj.restrict mobiusBdry) _
    mobiusBdryHomeo (fun x ↦ Circle.ext (sq_eq_of_mem_mobiusBdry x.2)) h)

/-- The point `(0, 1)` of `S³`. -/
def pt01 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- The point `(1, 0)` of `S³`. -/
def pt10 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- The Hopf map (`n = 1`) sends `(0, 1)` to `0` and `(1, 0)` to `∞`.
Catalogue: ht-con-euler-number-of-a-circle-bundle-over-s-2. -/
theorem hopf_values :
    EulerCircleBundle.proj 1 (LensSpace.mk (Nat.succPNat 0) 1 isCoprime_one_right pt01) =
        ((0 : ℂ) : OnePoint ℂ) ∧
      EulerCircleBundle.proj 1 (LensSpace.mk (Nat.succPNat 0) 1 isCoprime_one_right pt10) = ∞ := by
  constructor
  · show EulerCircleBundle.hopfMap pt01 = _
    simp [EulerCircleBundle.hopfMap, pt01]
  · show EulerCircleBundle.hopfMap pt10 = _
    simp [EulerCircleBundle.hopfMap, pt10]

/-- For `n = 1` the total space is `S³` itself: `S³ → L(1, 1)` is injective.
Catalogue: ht-con-euler-number-of-a-circle-bundle-over-s-2. -/
theorem eulerOne_injective :
    Function.Injective fun w ↦
      (LensSpace.mk (Nat.succPNat 0) 1 isCoprime_one_right w : EulerCircleBundle 1) := by
  have hr : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (∃ k : ℤ, (y : EuclideanSpace ℂ (Fin 2)) = LensSpace.diagRotation (Nat.succPNat 0) 1 k x) →
        id x = id y := by
    rintro x y ⟨k, hk⟩
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    rw [id, id, hk]
    fin_cases i <;> simp [LensSpace.diagRotation, Complex.exp_two_pi_mul_I]
  intro x y h
  exact congrArg (Quot.lift id hr : LensSpace (Nat.succPNat 0) 1 isCoprime_one_right → _) h

/-- For `n = 0` the bundle is the product `S² × S¹`: it has a section.
Catalogue: ht-con-euler-number-of-a-circle-bundle-over-s-2. -/
theorem eulerZero_section : ∃ s : C(OnePoint ℂ, EulerCircleBundle 0),
    (EulerCircleBundle.proj 0).comp s = ContinuousMap.id _ :=
  ⟨(⟨fun z ↦ (z, 1), by fun_prop⟩ : C(OnePoint ℂ, OnePoint ℂ × Circle)),
    ContinuousMap.ext fun _ ↦ rfl⟩

/-- The action of `S¹ = SO(2)` on `E_n` preserves the fibres of `proj n`.
Catalogue: ht-con-euler-number-of-a-circle-bundle-over-s-2. -/
theorem proj_smul (n : ℕ) (g : Circle) (x : EulerCircleBundle n) :
    EulerCircleBundle.proj n (g • x) = EulerCircleBundle.proj n x := by
  cases n with
  | zero => rfl
  | succ n =>
    induction x using Quot.ind with | _ w => ?_
    change EulerCircleBundle.hopfMap (EulerCircleBundle.sphereSMul _ w) =
      EulerCircleBundle.hopfMap w
    have hc : ((EulerCircleBundle.root n.succPNat g : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    simp only [EulerCircleBundle.hopfMap, ContinuousMap.coe_mk, EulerCircleBundle.sphereSMul,
      PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or, mul_div_mul_left _ _ hc]

end SphereBundleSanity
