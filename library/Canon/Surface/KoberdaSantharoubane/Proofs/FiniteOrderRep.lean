/-
An infinite linear image of a surface group in which every simple element has finite order.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Bordism.Double
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.FiniteOrderSimple.Affine
import Canon.Lemmas.Surface.FiniteOrderSimple.SimpleDichotomy

/-!
# The representation with simple elements of finite order

For a closed surface of genus at least two, a finite linear representation in which the detectable
elements fix only zero and a crossed homomorphism which is no coboundary give an affine
representation with infinite image in which every simple element has finite order.  A surface with
boundary and negative Euler characteristic is a retract of a closed surface of genus at least two,
its double, so its simple elements go to simple elements and the same construction applies, with
a crossed homomorphism on its free group.

## Main result

* `Surface.FiniteOrderSimple.exists_finiteOrder_rep`
-/

open Set Topology

universe u

namespace Surface

namespace FiniteOrderSimple

/-- A free group on at least two generators is not commutative. -/
theorem exists_not_commute_freeGroup {k : ℕ} (hk : 2 ≤ k) :
    ∃ a b : FreeGroup (Fin k), a * b ≠ b * a := by
  refine ⟨FreeGroup.of ⟨0, by omega⟩, FreeGroup.of ⟨1, by omega⟩, fun h => ?_⟩
  have h' := congrArg (FreeGroup.lift fun i : Fin k =>
    if (i : ℕ) = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2) h
  revert h'
  simp only [map_mul, FreeGroup.lift_apply_of, if_true, one_ne_zero, if_false]
  decide

/-- The groups of the sphere and of the torus are commutative. -/
theorem commute_surfaceGroup {g : ℕ} (hg : g < 2) (a b : SurfaceGroup g) : a * b = b * a := by
  have hgen : ∀ i j : Fin g ⊕ Fin g,
      (PresentedGroup.of i : SurfaceGroup g) * PresentedGroup.of j =
        PresentedGroup.of j * PresentedGroup.of i := by
    intro i j
    obtain rfl : g = 1 := by rcases i with i | i <;> exact by have := i.pos; omega
    have h : handleComm (g := 1) 0 = 1 := by simpa using prod_handleComm (g := 1)
    rw [handleComm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
    · exact h
    · exact h.symm
  have hclos : ∀ x : SurfaceGroup g, x ∈ Subgroup.closure
      (range (PresentedGroup.of : Fin g ⊕ Fin g → SurfaceGroup g)) := fun x => by
    rw [PresentedGroup.closure_range_of]; trivial
  exact Subgroup.closure_induction₂ (p := fun x y _ _ => x * y = y * x)
    (fun x y hx hy => by obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy; exact hgen i j)
    (fun x _ => by simp) (fun x _ => by simp)
    (fun x y z _ _ _ h₁ h₂ => Commute.mul_left h₁ h₂)
    (fun x y z _ _ _ h₁ h₂ => Commute.mul_right h₁ h₂)
    (fun x y _ _ h => Commute.inv_left h) (fun x y _ _ h => Commute.inv_right h)
    (hclos a) (hclos b)

/-- The group of a closed surface of genus `G` is the standard surface group. -/
theorem nonempty_mulEquiv_standardGroup {C : Type u} [TopologicalSpace C] {G : ℕ}
    (hC : IsOfType C G 0 0) (x : C) :
    Nonempty (FundamentalGroup C x ≃* SurfaceGroup G) := by
  obtain ⟨h⟩ := nonempty_homeomorph_of_isOfType hC
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard G)))
  obtain ⟨f⟩ := nonempty_fundamentalGroup_standard_mulEquiv G (h x)
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h x)).trans f⟩

/-- A linear group of infinite image has positive dimension. -/
theorem pos_of_infinite_range {π : Type*} [Group π] {d : ℕ}
    {ρ : π →* Matrix.GeneralLinearGroup (Fin d) ℂ} (h : (range ρ).Infinite) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd (toFinite (range ρ)) h
  · exact hd

/-- **The affine representation of a detected group.**  If a group maps to the standard surface
group so that a set of elements goes to detectable ones, and carries for every finite linear
representation of that group a crossed homomorphism without fixed point, then it has a linear
representation with infinite image in which those elements have finite order, and a normal
subgroup of finite index with a nontrivial homomorphism to an abelian group killing the powers
of those elements that lie in it. -/
theorem exists_rep_of_detectable {π : Type*} [Group π] {G : ℕ} (hG : 2 ≤ G)
    (f : π →* SurfaceGroup G) {P : π → Prop} (hP : ∀ x, P x → IsDetectable (f x))
    (hc : ∀ (d : ℕ) (T : SurfaceGroup G →* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))), 0 < d →
      (∀ i v, T (PresentedGroup.of (Sum.inl i)) v = v → v = 0) →
      ∃ c : π → Fin d → ℂ, (∀ x y, c (x * y) = c x + T (f x) (c y)) ∧
        ¬ ∃ u, ∀ x, T (f x) u + c x = u) :
    ∃ (d : ℕ) (ρ : π →* Matrix.GeneralLinearGroup (Fin d) ℂ) (K : Subgroup π)
      (θ : K →* Multiplicative (Fin d → ℂ)), 0 < d ∧ K.Normal ∧ K.FiniteIndex ∧
      (range ρ).Infinite ∧ (∀ x, P x → IsOfFinOrder (ρ x)) ∧ θ ≠ 1 ∧
      ∀ x, P x → ∀ (m : ℤ) (hm : x ^ m ∈ K), θ ⟨x ^ m, hm⟩ = 1 := by
  obtain ⟨d₀, T, hd₀, hfin, hT⟩ := exists_fixedPointFree_rep hG
  obtain ⟨c, hmul, hno⟩ := hc d₀ T hd₀ fun i v => hT _ (isDetectable_of _) v
  obtain ⟨d, ρ, K, θ, hK, hKi, hord, -, hkill, hH⟩ := exists_rep_of_crossed (T.comp f)
    (hfin.subset (range_comp_subset_range f T)) c hmul
  obtain ⟨hinf, k, -, hk⟩ := hH ⊤ fun ⟨u, hu⟩ => hno ⟨u, fun x => hu x trivial⟩
  rw [Subgroup.coe_top, image_univ] at hinf
  refine ⟨d, ρ, K, θ, pos_of_infinite_range hinf, hK, hKi, hinf,
    fun x hx => hord x (hT _ (hP x hx)), fun h => hk (by rw [h]; rfl),
    fun x hx => hkill x (hT _ (hP x hx))⟩

/-- **A surface is a retract of a closed surface of genus at least two.**  A surface with
boundary and negative Euler characteristic embeds in a closed oriented surface of genus at
least two so as to be injective on fundamental groups. -/
theorem exists_closed_of_boundary {S : Type u} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hn : 0 < n) (h : 2 < 2 * g + n) (x₀ : S) :
    ∃ (C : Type) (_ : TopologicalSpace C) (G : ℕ) (j : C(S, C)), 2 ≤ G ∧ IsOfType C G 0 0 ∧
      IsEmbedding j ∧ Function.Injective (FundamentalGroup.map j x₀) ∧
      Nonempty (FundamentalGroup S x₀ ≃* FreeGroup (Fin (2 * g + n - 1))) := by
  obtain ⟨N, W, ⟨e⟩⟩ := hS.exists_bordism
  obtain ⟨D, i, r, hri⟩ := BordismB.exists_double_retraction W
  have := hS.connectedSpace
  have := hS.compactSpace
  set c : ConnectedComponents D.carrier := ConnectedComponents.mk (i (e.symm x₀)) with hc
  have hcl : IsClosed (ConnectedComponents.mk ⁻¹' {c} : Set D.carrier) := by
    rw [hc, connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hmem : ∀ x : S, i (e.symm x) ∈ (ConnectedComponents.mk ⁻¹' {c} : Set D.carrier) :=
    fun x => by
    rw [hc, connectedComponents_preimage_singleton]
    exact (isPreconnected_range (by fun_prop : Continuous fun x => i (e.symm x)))
      |>.subset_connectedComponent ⟨x₀, rfl⟩ ⟨x, rfl⟩
  let C := ↥(ConnectedComponents.mk ⁻¹' {c} : Set D.carrier)
  have htype : IsOfType C (BordismB.genus D c) 0 0 := by
    have hcount : BordismB.endCount D c = 0 := by
      have hE : IsEmpty (ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier) :=
        ⟨fun a => by
          obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe a
          exact isEmptyElim z⟩
      have : IsEmpty (ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier ⊕
          ConnectedComponents (BordismB.ClosedOrientedManifold.empty 1).carrier) := inferInstance
      rw [BordismB.endCount]
      exact Nat.card_of_isEmpty
    have h' := BordismB.isTyped D c
    rwa [hcount] at h'
  let j : C(S, C) := ⟨fun x => ⟨i (e.symm x), hmem x⟩, by fun_prop⟩
  let q : C(C, S) := ⟨fun y => e (r (Subtype.val y)),
    e.continuous.comp (r.continuous.comp continuous_subtype_val)⟩
  have hqj : q.comp j = ContinuousMap.id S := by
    ext x
    show e (r (i (e.symm x))) = x
    rw [show r (i (e.symm x)) = e.symm x from DFunLike.congr_fun hri (e.symm x),
      e.apply_symm_apply]
  have hji : Function.Injective j := fun x y hxy => by
    simpa using (DFunLike.congr_fun hqj x).symm.trans
      ((congrArg q hxy).trans (DFunLike.congr_fun hqj y))
  have hinj := FundamentalGroup.map_injective_of_comp_eq_id j q hqj x₀
  obtain ⟨f⟩ : Nonempty (FundamentalGroup S x₀ ≃* FreeGroup (Fin (2 * g + n - 1))) := by
    obtain ⟨f⟩ := (hS.of_homeomorph e.symm).nonempty_mulEquiv_freeGroup hn (e.symm x₀)
    exact ⟨(MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e.symm x₀)).trans f⟩
  refine ⟨C, inferInstance, _, j, ?_, htype, (j.continuous.isClosedEmbedding hji).isEmbedding,
    hinj, ⟨f⟩⟩
  -- the double has genus at least two: its group is not commutative
  by_contra hG
  obtain ⟨a, b, hab⟩ := exists_not_commute_freeGroup (k := 2 * g + n - 1) (by omega)
  obtain ⟨eC⟩ := nonempty_mulEquiv_standardGroup htype (j x₀)
  have hcomm := commute_surfaceGroup (not_le.1 hG) (eC (FundamentalGroup.map j x₀ (f.symm a)))
    (eC (FundamentalGroup.map j x₀ (f.symm b)))
  simp only [← map_mul] at hcomm
  have hff := congrArg f (hinj (eC.injective hcomm))
  simp only [map_mul, MulEquiv.apply_symm_apply] at hff
  exact hab hff

/-- **A linear representation with infinite image and simple elements of finite order.**  For
every compact orientable surface of negative Euler characteristic the fundamental group has such
a representation, together with a normal subgroup of finite index and a nontrivial homomorphism
from it to an abelian group which kills the powers of simple elements lying in it. -/
theorem exists_finiteOrder_rep {S : Type u} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (h : 2 < 2 * g + n) (x₀ : S) :
    ∃ (d : ℕ) (ρ : FundamentalGroup S x₀ →* Matrix.GeneralLinearGroup (Fin d) ℂ)
      (K : Subgroup (FundamentalGroup S x₀)) (θ : K →* Multiplicative (Fin d → ℂ)),
      0 < d ∧ K.Normal ∧ K.FiniteIndex ∧ (range ρ).Infinite ∧
      (∀ x, IsSimpleElement x → IsOfFinOrder (ρ x)) ∧ θ ≠ 1 ∧
      ∀ x, IsSimpleElement x → ∀ (m : ℤ) (hm : x ^ m ∈ K), θ ⟨x ^ m, hm⟩ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨e⟩ := nonempty_mulEquiv_standardGroup hS x₀
    refine exists_rep_of_detectable (G := g) (by omega) e.toMonoidHom
      (fun x hx => isDetectable_of_isSimpleElement hS e hx) fun d T hd hT => ?_
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨c, hmul, hno⟩ := exists_crossed_surface (by omega) T hT
    refine ⟨c ∘ e, fun x y => ?_, fun ⟨u, hu⟩ => hno ⊤ trivial trivial ⟨u, fun x _ => ?_⟩⟩
    · show c (e (x * y)) = _
      rw [map_mul]
      exact hmul (e x) (e y)
    · simpa using hu (e.symm x)
  · obtain ⟨C, _, G, j, hG, hC, hj, hinj, ⟨f⟩⟩ := exists_closed_of_boundary hS hn h x₀
    obtain ⟨e⟩ := nonempty_mulEquiv_standardGroup hC (j x₀)
    refine exists_rep_of_detectable hG (e.toMonoidHom.comp (FundamentalGroup.map j x₀))
      (fun x hx => isDetectable_of_isSimpleElement hC e (isSimpleElement_map j hj hinj hx))
      fun d T hd _ => ?_
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨c, hmul, hno⟩ := exists_crossed_freeGroup
      (a := (⟨0, by omega⟩ : Fin (2 * g + n - 1))) (b := ⟨1, by omega⟩) (by simp)
      ((T.comp (e.toMonoidHom.comp (FundamentalGroup.map j x₀))).comp f.symm.toMonoidHom)
    refine ⟨c ∘ f, fun x y => ?_, fun ⟨u, hu⟩ => hno ⟨u, fun x => ?_⟩⟩
    · show c (f (x * y)) = _
      rw [map_mul, hmul]
      simp
    · simpa using hu (f.symm x)

end FiniteOrderSimple

end Surface
