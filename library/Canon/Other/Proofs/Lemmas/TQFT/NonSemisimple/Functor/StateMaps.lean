import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Parameter
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning

/-!
# Maps of state spaces of relabellings and of degree shifts

Relabellings induce isomorphisms of state spaces and shifts of states by degrees endomorphisms,
whose common eigenspaces are the parts of the multidegrees. So parts of different multidegrees
are independent, and shifts acting by factors on two parts act on the union by the product.

Uniqueness and associativity of composites and existence and uniqueness of the values are
hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_linearEquiv_relabel`, `Canon.IsStatePairing.exists_shiftMap`;
* `Canon.mem_multidegreePart_of_shift`, `Canon.IsStatePairing.iSupIndep_multidegreePart`;
* `Canon.IsStatePairing.vector_degreeShift_disjointUnion`;
* `Canon.DecoratedCobordism.IsComposite.degreeShift_disjointSum`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

private lemma append_add {α : Type*} [Add α] {m n : ℕ} (f f' : Fin m → α) (g g' : Fin n → α) :
    Fin.append f g + Fin.append f' g' = Fin.append (f + f') (g + g') :=
  funext fun i ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i

variable {P : StatePairing r}

/-- A vector on which the shifts of states by degrees act by the factor of a multidegree lies in
the part of that multidegree. -/
theorem mem_multidegreePart_of_shift {S : DecoratedSurface r} {k : Fin S.numComponents → ℤ}
    {x : decoratedStateSpace P S}
    (h : ∀ (ϕ : Fin S.numComponents → ℂ) (f : decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P
      S),
      (∀ W, f (universalSpace.vector (P S) W) =
          universalSpace.vector (P S) (W.degreeShift fun i ↦ QuotientAddGroup.mk (ϕ i))) →
        f x = degreeFactor r k ϕ • x) :
    x ∈ multidegreePart P S k := fun ϕ _ f hM hf ↦
  h ϕ f fun W ↦ (hf W).2 _ ((W.isComposite_degreeCylinder _).of_isDiffeomorphic
    (isDiffeomorphic_refl W) hM.isDiffeomorphic_degreeCylinder.symm (isDiffeomorphic_refl _))

variable (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  {A B S T : DecoratedSurface r}

include hC hU hA in
/-- A cobordism through which degree cylinders pass, beside an identity: shifting a state and
composing is composing and shifting. -/
theorem DecoratedCobordism.IsComposite.degreeShift_disjointSum {G : DecoratedCobordism A S}
    {a : Fin A.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {s : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hG : IsComposite (A.degreeCylinder a) G (G.degreeShift s))
    (b : Fin B.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {R : DecoratedSurface r} {W : DecoratedCobordism R (A.disjointUnion B)} {X}
    (hX : IsComposite W (G.disjointSum B.identityCylinder) X) :
    IsComposite (W.degreeShift (Fin.append a b)) (G.disjointSum B.identityCylinder)
      (X.degreeShift (Fin.append s b)) := by
  have hK := (isDisjointUnion_disjointSum G B.identityCylinder).degreeShift s b
  have h₂ := hG.disjointUnion (isComposite_identityCylinder (B.degreeCylinder b))
    (A.isDisjointUnion_degreeCylinder B a b) (isDisjointUnion_disjointSum _ _) hK
  obtain ⟨Y, hY⟩ := hC (W.degreeShift (Fin.append a b)) (G.disjointSum B.identityCylinder)
  exact hY.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hU _ _ _ _ ((W.isComposite_degreeCylinder _).assoc hC hA hY h₂) (hX.degreeShift _))

namespace IsStatePairing

include hP hZ hU in
/-- A relabelling induces an isomorphism of state spaces, which relabels the states. -/
theorem exists_linearEquiv_relabel (L : Relabelling S T) :
    ∃ e : decoratedStateSpace P S ≃ₗ[ℂ] decoratedStateSpace P T,
      ∀ W, e (universalSpace.vector (P S) W) = universalSpace.vector (P T) (W.relabel L) := by
  obtain ⟨f, -, hf⟩ := hP.exists_isStateSpaceMap_relabel hZ (fun _ _ ↦ hU) L
  obtain ⟨g, -, hg⟩ := hP.exists_isStateSpaceMap_relabel hZ (fun _ _ ↦ hU) L.symm
  have hback : ∀ {A B : DecoratedSurface r} (L : Relabelling A B) (L' : Relabelling B A),
      (∀ x, L'.toDiffeomorph (L.toDiffeomorph x) = x) → ∀ W,
        universalSpace.vector (P A) ((W.relabel L).relabel L') = universalSpace.vector (P A) W :=
    fun L L' h W ↦
      hP.vector_eq_of_isDiffeomorphic hZ ((isDiffeomorphic_relabel_relabel W L L').trans
      (isDiffeomorphic_relabel_of_eq W _ h))
  refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext_on_range universalSpace.span_vector fun W ↦ ?_)
    (LinearMap.ext_on_range universalSpace.span_vector fun W ↦ ?_), hf⟩
  · show f (g (universalSpace.vector (P T) W)) = universalSpace.vector (P T) W
    rw [hg, hf, hback L.symm L (fun x ↦ L.toDiffeomorph.apply_symm_apply x)]
  · show g (f (universalSpace.vector (P S) W)) = universalSpace.vector (P S) W
    rw [hf, hg, hback L L.symm (fun x ↦ L.toDiffeomorph.symm_apply_apply x)]

include hP hZ hU hA in
/-- Shifting states by a degree induces an endomorphism of the state space. -/
theorem exists_shiftMap (S : DecoratedSurface r)
    (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ f : decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P S,
      IsStateSpaceMap P (S.degreeCylinder ϕ) f ∧
      ∀ W, f (universalSpace.vector (P S) W) = universalSpace.vector (P S) (W.degreeShift ϕ) := by
  obtain ⟨f, hf⟩ := exists_isStateSpaceMap hP hZ hU hA (S.degreeCylinder ϕ)
  exact ⟨f, hf, fun W ↦ (hf W).2 _ (W.isComposite_degreeCylinder ϕ)⟩

include hP hZ hU hA in
/-- Parts of different multidegrees are independent. -/
theorem iSupIndep_multidegreePart (S : DecoratedSurface r) :
    iSupIndep (multidegreePart P S) := by
  classical
  have key : ∀ (k : Fin S.numComponents → ℤ) (s : Finset (Fin S.numComponents → ℤ)), k ∉ s →
      multidegreePart P S k ⊓ ⨆ j ∈ s, multidegreePart P S j = ⊥ := by
    intro k s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert l s hl ih =>
      intro hk
      rw [Finset.mem_insert, not_or] at hk
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk.1
      have hd : (k i : ℂ) - l i ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne hi)
      have hh : (halfOrder r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by
        have := Nat.AtLeastTwo.prop (n := r)
        unfold halfOrder
        split <;> omega)
      let ϕ : Fin S.numComponents → ℂ :=
        Pi.single i (1 / (-2 * (halfOrder r : ℂ) * ((k i : ℂ) - l i)))
      have hsum : ∀ m : Fin S.numComponents → ℤ, ∑ j, (m j : ℂ) * ϕ j = (m i : ℂ) * ϕ i :=
        fun m ↦ Finset.sum_eq_single i (fun j _ hj ↦ by simp [ϕ, hj]) (by simp)
      have hne : degreeFactor r k ϕ ≠ degreeFactor r l ϕ := fun e ↦ by
        have h1 : qPow r (-2 * (halfOrder r : ℂ) * ((k i : ℂ) * ϕ i) -
            -2 * (halfOrder r : ℂ) * ((l i : ℂ) * ϕ i)) = 1 := by
          rw [qPow_sub, ← hsum k, ← hsum l]
          exact (div_eq_one_iff_eq (qPow_ne_zero _ _)).2 e
        have hz : -2 * (halfOrder r : ℂ) * ((k i : ℂ) * ϕ i) -
            -2 * (halfOrder r : ℂ) * ((l i : ℂ) * ϕ i) = 1 := by
          simp only [ϕ, Pi.single_eq_same]
          field_simp
        obtain ⟨n, hn⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 (hz ▸ h1)
        have : (2 * r * n : ℤ) = 1 := by exact_mod_cast hn.symm
        have h2 : (2 : ℤ) ∣ 1 := ⟨r * n, by rw [← this]; ring⟩
        norm_num at h2
      obtain ⟨f, hfM, -⟩ := exists_shiftMap hU hA hP hZ S fun j ↦ QuotientAddGroup.mk (ϕ j)
      have hD := S.isDegreeCylinder_degreeCylinder fun j ↦ QuotientAddGroup.mk (ϕ j)
      refine eq_bot_iff.2 fun x hx ↦ ?_
      rw [Finset.iSup_insert] at hx
      obtain ⟨hxk, hx⟩ := Submodule.mem_inf.1 hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      have hfz : f z ∈ ⨆ j ∈ s, multidegreePart P S j := by
        refine (iSup₂_le fun j hj ↦ ?_ : (⨆ j ∈ s, multidegreePart P S j) ≤
          Submodule.comap f (⨆ j ∈ s, multidegreePart P S j)) hz
        intro w hw
        rw [Submodule.mem_comap, hw ϕ _ f hD hfM]
        exact Submodule.smul_mem _ _ (le_iSup₂ (f := fun j _ ↦ multidegreePart P S j) j hj hw)
      have e : (degreeFactor r k ϕ - degreeFactor r l ϕ) • (y + z) =
          f z - degreeFactor r l ϕ • z := by
        rw [sub_smul, ← hxk ϕ _ f hD hfM, map_add, hy ϕ _ f hD hfM, smul_add]
        abel
      have h0 := (ih hk.2).le (Submodule.mem_inf.2
        ⟨Submodule.smul_mem _ (degreeFactor r k ϕ - degreeFactor r l ϕ) hxk,
          e ▸ Submodule.sub_mem _ hfz (Submodule.smul_mem _ _ hz)⟩)
      exact (Submodule.mem_bot ℂ).2
        ((smul_eq_zero.1 ((Submodule.mem_bot ℂ).1 h0)).resolve_left (sub_ne_zero.2 hne))
  refine iSupIndep_def.2 fun k ↦ Submodule.disjoint_def.2 fun x hxk hx ↦ ?_
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx
  refine (Submodule.mem_bot ℂ).1 ((key k (s.erase k) (Finset.notMem_erase k s)).le
    (Submodule.mem_inf.2 ⟨hxk, (iSup₂_le fun j hj ↦ iSup_le fun hjk ↦ ?_ :
      (⨆ j ∈ s, ⨆ (_ : j ≠ k), multidegreePart P S j) ≤
        ⨆ j ∈ s.erase k, multidegreePart P S j) hs⟩))
  exact le_iSup₂ (f := fun j _ ↦ multidegreePart P S j) j (Finset.mem_erase.2 ⟨hjk, hj⟩)

include hP hZ hU in
/-- Shifts acting by factors on the two parts of a union act by the product. -/
theorem vector_degreeShift_disjointUnion {A A' : DecoratedSurface r}
    {a : Fin A.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a' : Fin A'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {c c' : ℂ}
    (ha : ∀ (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (A.disjointUnion B)),
      universalSpace.vector (P _) (W.degreeShift (Fin.append a 0)) =
        c • universalSpace.vector (P _) W)
    (ha' : ∀ (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (A'.disjointUnion B)),
      universalSpace.vector (P _) (W.degreeShift (Fin.append a' 0)) =
        c' • universalSpace.vector (P _) W)
    (B : DecoratedSurface r)
    (W : DecoratedCobordism (empty r) ((A.disjointUnion A').disjointUnion B)) :
    universalSpace.vector (P _) (W.degreeShift (Fin.append (Fin.append a a') 0)) =
      (c * c') • universalSpace.vector (P _) W := by
  let L₁ := Relabelling.sumAssoc A A' B
  let L₂ := ((Relabelling.sumComm A A').sumRight B).trans (Relabelling.sumAssoc A' A B)
  let b₁ : Fin ((A.disjointUnion A').disjointUnion B).numComponents →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := Fin.append (Fin.append a 0) 0
  let b₂ : Fin ((A.disjointUnion A').disjointUnion B).numComponents →
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := Fin.append (Fin.append 0 a') 0
  have hab : b₂ + b₁ = (Fin.append (Fin.append a a') 0 :
      Fin ((A.disjointUnion A').disjointUnion B).numComponents →
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    refine (append_add (Fin.append 0 a') (Fin.append a 0) 0 0).trans ?_
    exact congrArg₂ (fun u v ↦ Fin.append u v)
      ((append_add 0 a a' 0).trans (congrArg₂ (fun u v ↦ Fin.append u v) (zero_add a)
        (add_zero a'))) (zero_add 0)
  have e₁ : ∀ V : DecoratedCobordism (empty r) ((A.disjointUnion A').disjointUnion B),
      ((V.degreeShift b₁).relabel L₁).IsDiffeomorphic
        ((V.relabel L₁).degreeShift (Fin.append a 0)) := fun V ↦ by
    refine V.isDiffeomorphic_degreeShift_relabel L₁ ?_
    have hr := fun y ↦ A.componentDegree_disjointUnion_inr (A'.disjointUnion B) a 0 y
    have kl := fun y ↦ (A.disjointUnion A').componentDegree_disjointUnion_inl B
      (Fin.append a 0) 0 y
    rintro ((x | x) | x)
    · exact (A.componentDegree_disjointUnion_inl (A'.disjointUnion B) a 0 x).trans
        ((kl (Sum.inl x)).trans (A.componentDegree_disjointUnion_inl A' a 0 x)).symm
    · exact (hr (Sum.inl x)).trans
        ((kl (Sum.inr x)).trans (A.componentDegree_disjointUnion_inr A' a 0 x)).symm
    · exact (hr (Sum.inr x)).trans
        ((A.disjointUnion A').componentDegree_disjointUnion_inr B (Fin.append a 0) 0 x).symm
  have e₂ : ∀ V : DecoratedCobordism (empty r) ((A.disjointUnion A').disjointUnion B),
      ((V.degreeShift b₂).relabel L₂).IsDiffeomorphic
        ((V.relabel L₂).degreeShift (Fin.append a' 0)) := fun V ↦ by
    refine V.isDiffeomorphic_degreeShift_relabel L₂ ?_
    have hr := fun y ↦ A'.componentDegree_disjointUnion_inr (A.disjointUnion B) a' 0 y
    have kl := fun y ↦ (A.disjointUnion A').componentDegree_disjointUnion_inl B
      (Fin.append 0 a') 0 y
    rintro ((x | x) | x)
    · exact (hr (Sum.inl x)).trans
        ((kl (Sum.inl x)).trans (A.componentDegree_disjointUnion_inl A' 0 a' x)).symm
    · exact (A'.componentDegree_disjointUnion_inl (A.disjointUnion B) a' 0 x).trans
        ((kl (Sum.inr x)).trans (A.componentDegree_disjointUnion_inr A' 0 a' x)).symm
    · exact (hr (Sum.inr x)).trans
        ((A.disjointUnion A').componentDegree_disjointUnion_inr B (Fin.append 0 a') 0 x).symm
  have h₁ : ∀ V, universalSpace.vector (P _) (V.degreeShift b₁) =
      c • universalSpace.vector (P _) V := fun V ↦ by
    obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ L₁
    apply e.injective
    rw [map_smul, he, he, hP.vector_eq_of_isDiffeomorphic hZ (e₁ V)]
    exact ha _ _
  have h₂ : ∀ V, universalSpace.vector (P _) (V.degreeShift b₂) =
      c' • universalSpace.vector (P _) V := fun V ↦ by
    obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ L₂
    apply e.injective
    rw [map_smul, he, he, hP.vector_eq_of_isDiffeomorphic hZ (e₂ V)]
    exact ha' _ _
  refine (congrArg (fun d ↦ universalSpace.vector (P _) (W.degreeShift d)) hab.symm).trans ?_
  rw [← degreeShift_degreeShift, h₁, h₂, smul_smul]

end IsStatePairing

end Canon

end
