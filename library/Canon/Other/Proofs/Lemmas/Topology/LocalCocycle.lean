import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.UnitInterval

/-!
# Values of paths from a cocycle that is given on small sets

Let every point of a space have an open neighbourhood, and let `τ a b` be an element of a group for
pairs of points, multiplicative on each of these neighbourhoods. Then there is exactly one
multiplicative value on homotopy classes of paths that agrees with `τ` on small paths.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {U : X → Set X}

/-- A value of classes of paths that is multiplicative for concatenation. -/
def IsPathCharacter (Φ : ∀ {a b : X}, Quotient a b → G) : Prop :=
  ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ p * Φ q

/-- A property of classes of paths that holds for small paths and passes to concatenations
holds for all classes. -/
theorem pathClass_induction_of_small (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z)
    {P : ∀ {a b : X}, Quotient a b → Prop}
    (small : ∀ z {a b : X} (p : Path a b), range p ⊆ U z → P (mk p))
    (trans : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), P p → P q → P (p.trans q))
    {a b : X} (p : Quotient a b) : P p := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨t, ht₀, htmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => γ ⁻¹' U z) (fun z => (hU z).preimage γ.continuous)
    fun s _ => mem_iUnion.2 ⟨γ s, hmem _⟩
  have step : ∀ k, P (mk (γ.subpath (t k) (t (k + 1)))) := fun k => by
    obtain ⟨z, hz⟩ := hsub k
    refine small z _ ?_
    rw [Path.range_subpath_of_le _ _ _ (htmono (Nat.le_succ k))]
    exact image_subset_iff.2 fun u hu => hz hu
  have h0 : P (mk (γ.subpath (t 0) (t 0))) := by
    refine small (γ (t 0)) _ ?_
    rw [Path.range_subpath_of_le _ _ _ le_rfl]
    rintro _ ⟨u, hu, rfl⟩
    obtain rfl : u = t 0 := le_antisymm hu.2 hu.1
    exact hmem _
  have all : ∀ k, P (mk (γ.subpath (t 0) (t k))) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t k) _⟩,
        Path.Homotopic.Quotient.mk_trans]
      exact trans _ _ ih (step k)
  have key : ∀ (u v : I) (hu : u = 0) (hv : v = 1),
      P (mk (γ.subpath u v)) → P (mk γ) := by
    rintro u v rfl rfl h
    rw [Path.subpath_zero_one] at h
    generalize_proofs e₁ e₂ at h
    revert h e₁ e₂
    have : ∀ (x y : X) (e₁ : x = a) (e₂ : y = b), P (mk (γ.cast e₁ e₂)) → P (mk γ) := by
      rintro x y rfl rfl h
      exact h
    exact fun e₁ e₂ h => this _ _ e₁ e₂ h
  exact key _ _ ht₀ (hn n le_rfl) (all n)

/-- A multiplicative value of paths is determined by its values on small paths. -/
theorem IsPathCharacter.ext (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z)
    {Φ Ψ : ∀ {a b : X}, Quotient a b → G}
    (hΦ : IsPathCharacter Φ) (hΨ : IsPathCharacter Ψ)
    (h : ∀ z {a b : X} (p : Path a b), range p ⊆ U z → Φ (mk p) = Ψ (mk p))
    {a b : X} (p : Quotient a b) : Φ p = Ψ p :=
  pathClass_induction_of_small hU hmem (P := fun p => Φ p = Ψ p) h
    (fun p q hp hq =>
      (hΦ p q).trans ((congrArg₂ (· * ·) hp hq).trans (hΨ p q).symm)) p

/-- **Monodromy of a local cocycle.** If `τ` is multiplicative on each member of a family of
neighbourhoods, some multiplicative value of paths agrees with it on small paths. -/
theorem exists_isPathCharacter_of_localCocycle (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z)
    (τ : X → X → G)
    (hτ : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, ∀ c ∈ U z, τ a b * τ b c = τ a c) :
    ∃ Φ : ∀ {a b : X}, Quotient a b → G, IsPathCharacter Φ ∧
      ∀ z {a b : X} (p : Path a b), range p ⊆ U z → Φ (mk p) = τ a b := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hone : ∀ z, ∀ a ∈ U z, τ a a = 1 := fun z a ha => by simpa using hτ z a ha a ha a ha
  have hinv : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, τ a b * τ b a = 1 := fun z a ha b hb => by
    rw [hτ z a ha b hb a ha, hone z a ha]
  let Z : FiberBundleCore X X G :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := id
      mem_baseSet_at := hmem
      coordChange := fun i j p g => g * (τ i p * τ p j)
      coordChange_self := fun i p hp g => by
        rw [hinv i i (hmem i) p (hp), mul_one]
      continuousOn_coordChange := fun i j => by
        rintro ⟨p, g⟩ ⟨⟨hi, hj⟩, -⟩
        refine (continuousAt_const (y := g * (τ i p * τ p j))).congr ?_ |>.continuousWithinAt
        filter_upwards [continuous_fst.continuousAt.eventually
            ((((hU i).inter (hU j)).inter (hU p)).mem_nhds
              (show p ∈ (U i ∩ U j) ∩ U p from ⟨⟨hi, hj⟩, hmem p⟩)),
          continuous_snd.continuousAt.eventually
            (show ∀ᶠ g' in 𝓝 g, g' = g by simp [nhds_discrete])] with q h₁ h₂
        rw [h₂, ← hτ i i (hmem i) p (hi) q.1 (h₁.1.1),
          ← hτ j q.1 (h₁.1.2) p (hj) j (hmem j), mul_assoc (τ i p),
          ← mul_assoc (τ p q.1), hinv p p (hmem p) q.1 (h₁.2), one_mul]
      coordChange_comp := fun i j k p hp g => by
        rw [mul_assoc, mul_assoc, ← mul_assoc (τ p j),
          hinv j p (hp.1.2) j (hmem j), one_mul] }
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  let val : ∀ {a b : X}, Quotient a b → G → G := fun {a b} p g =>
    (cov.monodromy p ⟨⟨a, g⟩, rfl⟩).1.2
  have hval : ∀ {a b : X} (p : Quotient a b) (g : G),
      cov.monodromy p ⟨⟨a, g⟩, rfl⟩ = ⟨⟨b, val p g⟩, rfl⟩ := by
    intro a b p g
    simp only [val]
    generalize cov.monodromy p ⟨⟨a, g⟩, rfl⟩ = w
    obtain ⟨⟨c, h⟩, hc⟩ := w
    obtain rfl : c = b := hc
    rfl
  have htrans : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c) (g : G),
      val (p.trans q) g = val q (val p g) := fun p q g => by
    simp only [val]
    rw [cov.monodromy_trans_apply, hval p g]
  have hsmall : ∀ z {a b : X} (p : Path a b), range p ⊆ U z → ∀ g : G,
      val (mk p) g = g * τ a b := by
    intro z a b p hp g
    have ha : a ∈ U z := (hp ⟨0, p.source⟩)
    have hb : b ∈ U z := (hp ⟨1, p.target⟩)
    have hz : z ∈ U z := (hmem z)
    let l := g * τ a z
    let Γ : Path (⟨a, g⟩ : Z.TotalSpace) ⟨b, g * τ a b⟩ :=
      { toFun := fun u => (Z.localTriv z).toOpenPartialHomeomorph.symm (p u, l)
        continuous_toFun :=
          ((Z.localTriv z).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          (p.continuous.prodMk continuous_const) fun u => by
            exact (Z.localTriv z).mem_target.2 (hp ⟨u, rfl⟩))
        source' := by
          simp only [FiberBundleCore.localTriv_symm_apply, Path.source, Z, id, l]
          rw [hone a a (hmem a), mul_one, mul_assoc, hinv z a ha z hz, mul_one]
        target' := by
          simp only [FiberBundleCore.localTriv_symm_apply, Path.target, Z, id, l]
          rw [hone b b (hmem b), mul_one, mul_assoc, hτ z a ha z hz b hb] }
    have h : cov.monodromy (mk p) ⟨⟨a, g⟩, rfl⟩ = ⟨⟨b, g * τ a b⟩, rfl⟩ := by
      refine cov.monodromy_eq_of_map_eq (mk Γ) ?_
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg mk (Path.ext (funext fun u => rfl))
    simp only [val]
    rw [h]
  have hleft : ∀ {a b : X} (p : Quotient a b), ∀ g : G, val p g = g * val p 1 := fun {a b} p =>
    pathClass_induction_of_small hU hmem (P := fun p => ∀ g : G, val p g = g * val p 1)
      (fun z a b p hp g => by rw [hsmall z p hp g, hsmall z p hp 1, one_mul])
      (fun p q hp hq g => by rw [htrans, htrans, hq, hp, mul_assoc, ← hq]) p
  refine ⟨fun p => val p 1, fun p q => ?_, fun z a b p hp => ?_⟩
  · change val (p.trans q) 1 = val p 1 * val q 1
    rw [htrans, hleft]
  · change val (mk p) 1 = τ a b
    rw [hsmall z p hp, one_mul]

end Canon
