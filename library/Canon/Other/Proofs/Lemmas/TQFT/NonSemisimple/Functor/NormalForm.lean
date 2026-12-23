import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelComm
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Consequences of the normal form of states

Suppose that the states of `S ⊔ B` are spanned by composites with finitely many cobordisms to
`S` from unions of grading spheres, beside the identity of `B`, through which degree cylinders
pass. Merging spheres two at a time shows that each union of spheres beside a sphere has at most
one state up to factors, and the shift on a sphere that the degree cylinders act on these by the
factors of the degrees. So the graded spaces are finite-dimensional and the direct sums of their
multidegree parts, and the maps of cobordisms keep the total degree.

Existence, uniqueness and associativity of composites, existence and uniqueness of the values, the
normal form, the injectivity of merging, the states of single spheres and their shifts are
hypotheses here.

## Main results

* `Canon.IsStatePairing.finite_gradedStateSpace`;
* `Canon.IsStatePairing.isInternal_gradedMultidegreePart`;
* `Canon.IsStatePairing.map_gradedMultidegreePart_le`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The part of an index of an independent family is covered by the members lying in it of a
spanning family each member of which lies in some part. -/
lemma iSupIndep.le_biSup_of_iSup_eq_top {M : Type*} [AddCommGroup M] [Module ℂ M] {ι κ : Type*}
    {p : κ → Submodule ℂ M} (hp : iSupIndep p) {f : ι → Submodule ℂ M} {σ : ι → κ}
    (hf : ∀ i, f i ≤ p (σ i)) (htop : ⨆ i, f i = ⊤) (k : κ) :
    p k ≤ ⨆ (i) (_ : σ i = k), f i := by
  intro x hx
  have hsplit : x ∈ (⨆ (i) (_ : σ i = k), f i) ⊔ ⨆ (j) (_ : j ≠ k), p j := by
    refine (iSup_le fun i ↦ ?_ : (⨆ i, f i) ≤ _) (htop ▸ Submodule.mem_top)
    rcases eq_or_ne (σ i) k with h | h
    · exact le_sup_of_le_left (le_iSup₂ (f := fun i (_ : σ i = k) ↦ f i) i h)
    · exact le_sup_of_le_right ((hf i).trans (le_iSup₂ (f := fun j (_ : j ≠ k) ↦ p j) (σ i) h))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hsplit
  have hy' : y ∈ p k := (iSup₂_le fun i h ↦ h ▸ hf i : (⨆ (i) (_ : σ i = k), f i) ≤ p k) hy
  have hz' : z ∈ p k := by simpa using Submodule.sub_mem _ hx hy'
  rw [Submodule.disjoint_def.1 (iSupIndep_def.1 hp k) z hz' hz, add_zero]
  exact hy

/-- Independent families in the summands give one independent family in the direct sum. -/
lemma iSupIndep.sigma_map_lof {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {κ : ι → Type*} {q : ∀ i, κ i → Submodule ℂ (V i)}
    (hq : ∀ i, iSupIndep (q i)) :
    iSupIndep fun a : Σ i, κ i ↦ (q a.1 a.2).map (DirectSum.lof ℂ ι V a.1) := by
  refine iSupIndep_def.2 fun ⟨i, j⟩ ↦ Submodule.disjoint_def.2 fun x hxk hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hxk
  have hle : (⨆ (b : Σ i, κ i) (_ : b ≠ ⟨i, j⟩), (q b.1 b.2).map (DirectSum.lof ℂ ι V b.1)) ≤
      Submodule.comap (DirectSum.component ℂ ι V i) (⨆ (l) (_ : l ≠ j), q i l) := by
    refine iSup₂_le fun ⟨i', j'⟩ hb ↦ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [Submodule.mem_comap]
    by_cases hi : i' = i
    · subst hi
      rw [DirectSum.component.lof_self]
      exact Submodule.mem_iSup_of_mem j'
        (Submodule.mem_iSup_of_mem (fun e ↦ hb (e ▸ rfl)) hz)
    · rw [show DirectSum.component ℂ ι V i (DirectSum.lof ℂ ι V i' z) = 0 from
        DFinsupp.single_eq_of_ne (Ne.symm hi)]
      exact zero_mem _
  have hy' := Submodule.mem_comap.1 (hle hx)
  rw [DirectSum.component.lof_self] at hy'
  rw [Submodule.disjoint_def.1 (iSupIndep_def.1 (hq i) j) y hy hy', map_zero]

/-- A submodule of a direct sum that holds every summand is everything. -/
lemma eq_top_of_forall_range_lof_le {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {p : Submodule ℂ (DirectSum ι V)}
    (h : ∀ i, LinearMap.range (DirectSum.lof ℂ ι V i) ≤ p) : p = ⊤ := by
  refine eq_top_iff.2 fun x hx ↦ ?_
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of i v =>
    rw [← DirectSum.lof_eq_of ℂ]
    exact h i ⟨v, rfl⟩

variable {P : StatePairing r}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hQ : ∀ k l n : ℤ, n = k + l → ∃ Q : DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n), Q.IsPants k l)
  (hM : ∀ {k l n : ℤ} {B : DecoratedSurface r}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)}, Q.IsPants k l → ∀ f,
        IsStateSpaceMap P (B.identityCylinder.disjointSum Q) f → Function.Injective f)
  (hB : ∃ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall)
  (h0 : ∀ n : ℤ, n ≠ 0 → Subsingleton (decoratedStateSpace P (gradingSphere r n)))
  (h1 : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
    Submodule.span ℂ {universalSpace.vector (P (gradingSphere r (-0))) B} = ⊤)
  (hS : ∀ (B : DecoratedSurface r) (n : ℤ) (β : ℂ)
    (W : DecoratedCobordism (empty r) (B.disjointUnion (gradingSphere r n))),
      universalSpace.vector (P (B.disjointUnion (gradingSphere r n)))
          (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
        qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W)
  (hN : ∀ S : DecoratedSurface r, ∃ (ι : Type) (_ : Fintype ι)
    (n : ι → Fin S.numComponents → ℤ) (G : ∀ j, DecoratedCobordism (sphereUnion r (n j)) S),
    (∀ j (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComposite ((sphereUnion r (n j)).degreeCylinder
          (ϕ ∘ Fin.cast (numComponents_sphereUnion r _))) (G j) ((G j).degreeShift ϕ)) ∧
      ∀ B, Submodule.span ℂ {x | ∃ j W X, IsComposite W ((G j).disjointSum B.identityCylinder) X ∧
        universalSpace.vector (P (S.disjointUnion B)) X = x} = ⊤)

namespace IsStatePairing

include hP hZ hU hA hQ hM in
/-- Merging the spheres of a union with one more, beside any surface, is injective. -/
theorem exists_injective_merge : ∀ {c : ℕ} (n : Fin c → ℤ) (B : DecoratedSurface r) {l l' : ℤ},
    ∑ i, n i + l = l' → ∃ g :
      decoratedStateSpace P ((B.disjointUnion (sphereUnion r n)).disjointUnion (gradingSphere r l))
        →ₗ[ℂ] decoratedStateSpace P (B.disjointUnion (gradingSphere r l')),
      Function.Injective g := by
  intro c
  induction c with
  | zero =>
    intro n B l l' h
    obtain rfl : l = l' := by simpa using h
    obtain ⟨e, -⟩ := hP.exists_linearEquiv_relabel hU hZ
      ((Relabelling.sumEmpty B (empty r)).sumRight (gradingSphere r l))
    exact ⟨e.toLinearMap, e.injective⟩
  | succ c ih =>
    intro n B l l' h
    obtain ⟨e, -⟩ := hP.exists_linearEquiv_relabel hU hZ
      (((Relabelling.sumAssoc B (sphereUnion r (Fin.init n))
          (gradingSphere r (n (Fin.last c)))).symm.sumRight (gradingSphere r l)).trans
        (Relabelling.sumAssoc (B.disjointUnion (sphereUnion r (Fin.init n)))
          (gradingSphere r (n (Fin.last c))) (gradingSphere r l)))
    obtain ⟨Q, hQ'⟩ := hQ (n (Fin.last c)) l (n (Fin.last c) + l) rfl
    obtain ⟨f, hf⟩ := exists_isStateSpaceMap hP hZ hU hA
      ((B.disjointUnion (sphereUnion r (Fin.init n))).identityCylinder.disjointSum Q)
    obtain ⟨g, hg⟩ := ih (Fin.init n) B (l := n (Fin.last c) + l) (l' := l') (by
      rw [← h, Fin.sum_univ_castSucc, add_assoc]
      rfl)
    exact ⟨g ∘ₗ f ∘ₗ e.toLinearMap, hg.comp ((hM hQ' f hf).comp e.injective)⟩

include hP hZ hU hA hQ hM hB h0 h1 in
/-- A union of spheres beside a sphere has at most one state up to factors, and none unless the
degrees add up to zero. -/
theorem sphereUnion_stateSpace {c : ℕ} (n : Fin c → ℤ) (l : ℤ) :
    Module.Finite ℂ (decoratedStateSpace P ((sphereUnion r n).disjointUnion (gradingSphere r l))) ∧
      Module.finrank ℂ
          (decoratedStateSpace P ((sphereUnion r n).disjointUnion (gradingSphere r l))) ≤ 1 ∧
      (∑ i, n i + l ≠ 0 →
        Subsingleton
          (decoratedStateSpace P ((sphereUnion r n).disjointUnion (gradingSphere r l)))) := by
  obtain ⟨e, -⟩ := hP.exists_linearEquiv_relabel hU hZ
    ((Relabelling.ofEmptyLeft (empty r) (sphereUnion r n)).sumRight (gradingSphere r l))
  obtain ⟨g, hg⟩ := exists_injective_merge hU hA hP hZ hQ hM n (empty r) (l := l)
    (l' := ∑ i, n i + l) rfl
  obtain ⟨d, -⟩ := hP.exists_linearEquiv_relabel hU hZ
    (Relabelling.ofEmptyLeft (empty r) (gradingSphere r (∑ i, n i + l)))
  have hinj := d.symm.injective.comp (hg.comp e.injective)
  let f := d.symm.toLinearMap ∘ₗ g ∘ₗ e.toLinearMap
  have hf : Function.Injective f := hinj
  have hfin : Module.Finite ℂ (decoratedStateSpace P (gradingSphere r (∑ i, n i + l))) ∧
      Module.finrank ℂ (decoratedStateSpace P (gradingSphere r (∑ i, n i + l))) ≤ 1 := by
    rcases eq_or_ne (∑ i, n i + l) 0 with h | h
    · rw [h]
      obtain ⟨B, hB⟩ := hB
      have hb := h1 B hB
      have : Module.Finite ℂ (decoratedStateSpace P (gradingSphere r (-0))) :=
        ⟨⟨{universalSpace.vector _ B}, by rw [Finset.coe_singleton]; exact hb⟩⟩
      refine ⟨this, finrank_le_one (universalSpace.vector (P (gradingSphere r (-0))) B) fun x ↦ ?_⟩
      exact Submodule.mem_span_singleton.1 (hb ▸ Submodule.mem_top)
    · have := h0 _ h
      exact ⟨inferInstance, (Module.finrank_zero_of_subsingleton (R := ℂ)).le.trans zero_le_one⟩
  have := hfin.1
  exact ⟨Module.Finite.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans hfin.2,
    fun h ↦ have := h0 _ h; hf.subsingleton⟩

include hP hZ hU hS in
/-- The degree cylinder of a sphere beside any surface acts by the factor of the degree. -/
theorem vector_degreeShift_gradingSphere (n : ℤ) (β : ℂ) (B : DecoratedSurface r)
    (W : DecoratedCobordism (empty r) ((gradingSphere r n).disjointUnion B)) :
    universalSpace.vector (P _)
        (W.degreeShift (Fin.append (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) 0)) =
      qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W := by
  let L := Relabelling.sumComm (gradingSphere r n) B
  have e : ((W.degreeShift (Fin.append (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) 0)).relabel
      L).IsDiffeomorphic ((W.relabel L).degreeShift
        (Fin.append 0 fun _ : Fin 1 ↦ QuotientAddGroup.mk β)) := by
    refine W.isDiffeomorphic_degreeShift_relabel L ?_
    rintro (x | x)
    · exact (B.componentDegree_disjointUnion_inr (gradingSphere r n) 0
        (fun _ ↦ QuotientAddGroup.mk β) x).trans
          ((gradingSphere r n).componentDegree_disjointUnion_inl B
            (fun _ ↦ QuotientAddGroup.mk β) 0 x).symm
    · exact (B.componentDegree_disjointUnion_inl (gradingSphere r n) 0
        (fun _ ↦ QuotientAddGroup.mk β) x).trans
          ((gradingSphere r n).componentDegree_disjointUnion_inr B
            (fun _ ↦ QuotientAddGroup.mk β) 0 x).symm
  obtain ⟨d, hd⟩ := hP.exists_linearEquiv_relabel hU hZ L
  apply d.injective
  rw [map_smul, hd, hd, hP.vector_eq_of_isDiffeomorphic hZ e]
  exact hS _ n β _

include hP hZ hU hS in
/-- The degree cylinders act on the spheres of a union by the factors of the degrees. -/
theorem vector_degreeShift_sphereUnion : ∀ {c : ℕ} (n : Fin c → ℤ) (B : DecoratedSurface r)
    (ϕ : Fin (sphereUnion r n).numComponents → ℂ)
    (W : DecoratedCobordism (empty r) ((sphereUnion r n).disjointUnion B)),
    universalSpace.vector (P _) (W.degreeShift (Fin.append (fun i ↦ QuotientAddGroup.mk (ϕ i)) 0)) =
      degreeFactor r (n ∘ Fin.cast (numComponents_sphereUnion r n)) ϕ •
        universalSpace.vector (P _) W := by
  intro c
  induction c with
  | zero =>
    intro n B ϕ W
    have h : Fin.append (fun i ↦ QuotientAddGroup.mk (ϕ i))
        (0 : Fin B.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 :=
      funext fun i ↦ Fin.addCases (fun j : Fin 0 ↦ j.elim0)
        (fun j ↦ (Fin.append_right _ _ j).trans rfl) i
    have h1 : degreeFactor r (n ∘ Fin.cast (numComponents_sphereUnion r n)) ϕ = 1 :=
      (congrArg (qPow r) ((congrArg _ (Finset.sum_eq_zero fun (i : Fin 0) _ ↦ i.elim0)).trans
        (mul_zero _))).trans (qPow_zero r)
    exact ((congrArg (fun d ↦ universalSpace.vector (P _) (W.degreeShift d)) h).trans
      ((congrArg (universalSpace.vector (P _)) (degreeShift_zero W)).trans
        (one_smul ℂ _).symm)).trans (congrArg (· • _) h1.symm)
  | succ c ih =>
    intro n B ϕ W
    let A := sphereUnion r (Fin.init n)
    let Z := gradingSphere r (n (Fin.last c))
    let ϕ₀ : Fin A.numComponents → ℂ := fun i ↦ ϕ (Fin.castAdd 1 i)
    let β : ℂ := ϕ (Fin.natAdd A.numComponents (0 : Fin 1))
    have hfac : degreeFactor r (n ∘ Fin.cast (numComponents_sphereUnion r n)) ϕ =
        qPow r (-2 * (halfOrder r : ℂ) * n (Fin.last c) * β) *
          degreeFactor r (Fin.init n ∘ Fin.cast (numComponents_sphereUnion r _)) ϕ₀ := by
      rw [degreeFactor, degreeFactor, ← qPow_add]
      refine congrArg (qPow r) ?_
      have hs : ∑ i, ((n ∘ Fin.cast (numComponents_sphereUnion r n)) i : ℂ) * ϕ i =
          ∑ i, ((Fin.init n ∘ Fin.cast (numComponents_sphereUnion r _)) i : ℂ) * ϕ₀ i +
            (n (Fin.last c) : ℂ) * β := by
        refine (Fin.sum_univ_add (a := A.numComponents) (b := 1) _).trans ?_
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
        · rfl
        · rw [Fin.sum_univ_one]
          refine congrArg (fun z : Fin (c + 1) ↦ (n z : ℂ) * β) (Fin.ext ?_)
          exact numComponents_sphereUnion r (Fin.init n)
      rw [hs]
      ring
    have key := vector_degreeShift_disjointUnion hU hP hZ (A := A) (A' := Z)
      (a' := fun _ ↦ QuotientAddGroup.mk β)
      (fun B V ↦ ih (Fin.init n) B ϕ₀ V)
      (fun B V ↦ vector_degreeShift_gradingSphere hU hP hZ hS (n (Fin.last c)) β B V) B W
    have hϕ : (fun i ↦ QuotientAddGroup.mk (ϕ i) : Fin (A.numComponents + 1) →
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
          Fin.append (fun i ↦ QuotientAddGroup.mk (ϕ₀ i)) fun _ ↦ QuotientAddGroup.mk β :=
      funext fun i ↦ Fin.addCases (fun j ↦ (Fin.append_left (fun i ↦ (QuotientAddGroup.mk (ϕ₀ i) :
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) j).symm)
        (fun j ↦ by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        exact (Fin.append_right (fun i ↦ (QuotientAddGroup.mk (ϕ₀ i) :
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) 0).symm) i
    refine ((congrArg (fun d ↦ universalSpace.vector (P _) (W.degreeShift (Fin.append d 0)))
      hϕ).trans key).trans (congrArg (· • _) ?_)
    rw [hfac, mul_comm]

include hP hZ hU hS in
/-- The degree cylinders act on the spheres of a union by the factors of the degrees, the
components being numbered as the degrees. -/
theorem vector_degreeShift_sphereUnion_cast {c : ℕ} (n : Fin c → ℤ) (ϕ : Fin c → ℂ)
    (B : DecoratedSurface r)
    (W : DecoratedCobordism (empty r) ((sphereUnion r n).disjointUnion B)) :
    universalSpace.vector (P _) (W.degreeShift (Fin.append
        ((fun i ↦ QuotientAddGroup.mk (ϕ i)) ∘ Fin.cast (numComponents_sphereUnion r n)) 0)) =
      degreeFactor r n ϕ • universalSpace.vector (P _) W := by
  refine (vector_degreeShift_sphereUnion hU hP hZ hS n B
    (ϕ ∘ Fin.cast (numComponents_sphereUnion r n)) W).trans (congrArg (· • _) ?_)
  refine congrArg (fun z ↦ qPow r (-2 * (halfOrder r : ℂ) * z)) ?_
  exact (finCongr (numComponents_sphereUnion r n)).sum_comp fun i ↦ (n i : ℂ) * ϕ i

include hC hU hA hS in
/-- Composites with a cobordism through which degree cylinders pass, from a surface on which they
act by the factors of a multidegree, beside a sphere, lie in the part of that multidegree and the
degree of the sphere. -/
theorem range_le_multidegreePart {A S : DecoratedSurface r} {G : DecoratedCobordism A S}
    {k : Fin S.numComponents → ℤ} {l : ℤ}
    (h : ∀ ϕ : Fin S.numComponents → ℂ,
      ∃ a : Fin A.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsComposite (A.degreeCylinder a) G (G.degreeShift fun i ↦ QuotientAddGroup.mk (ϕ i)) ∧
        ∀ W, universalSpace.vector (P (A.disjointUnion (gradingSphere r l)))
            (W.degreeShift (Fin.append a 0)) =
          degreeFactor r k ϕ • universalSpace.vector (P _) W)
    {g} (hg : IsStateSpaceMap P (G.disjointSum (gradingSphere r l).identityCylinder) g) :
    LinearMap.range g ≤
      multidegreePart P (S.disjointUnion (gradingSphere r l)) (Fin.append k fun _ ↦ l) := by
  rw [LinearMap.range_eq_map, ← universalSpace.span_vector, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨W, rfl⟩, rfl⟩
  refine mem_multidegreePart_of_shift fun θ f hf ↦ ?_
  let ϕ : Fin S.numComponents → ℂ := fun i ↦ θ (Fin.castAdd 1 i)
  let β : ℂ := θ (Fin.natAdd S.numComponents (0 : Fin 1))
  obtain ⟨a, hGa, haW⟩ := h ϕ
  obtain ⟨X, hX⟩ := hC W (G.disjointSum (gradingSphere r l).identityCylinder)
  have hX' := IsComposite.degreeShift_disjointSum hC hU hA hGa
    (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) hX
  have hθ : (fun i ↦ QuotientAddGroup.mk (θ i)) =
      Fin.append (fun i ↦ (QuotientAddGroup.mk (ϕ i) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        fun _ : Fin 1 ↦ QuotientAddGroup.mk β := by
    funext i
    refine Fin.addCases (m := S.numComponents) (n := 1) (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact (Fin.append_left (fun i ↦ (QuotientAddGroup.mk (ϕ i) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) j).symm
    · obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      exact (Fin.append_right (fun i ↦ (QuotientAddGroup.mk (ϕ i) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ : Fin 1 ↦ QuotientAddGroup.mk β) 0).symm
  have ha : Fin.append a
        (fun _ : Fin 1 ↦ (QuotientAddGroup.mk β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      Fin.append a 0 + Fin.append 0 fun _ : Fin 1 ↦ QuotientAddGroup.mk β :=
    funext fun i ↦ Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i
  have hW : universalSpace.vector (P _) (W.degreeShift (Fin.append a fun _ : Fin 1 ↦
      QuotientAddGroup.mk β)) = (qPow r (-2 * (halfOrder r : ℂ) * l * β) * degreeFactor r k ϕ) •
        universalSpace.vector (P (A.disjointUnion (gradingSphere r l))) W :=
    ((congrArg (fun d ↦ universalSpace.vector (P _) (W.degreeShift d)) ha).trans
      ((congrArg (universalSpace.vector (P _)) (W.degreeShift_degreeShift _ _).symm).trans
        ((hS _ l β _).trans (congrArg _ (haW W))))).trans (smul_smul _ _ _)
  rw [(hg W).2 X hX]
  refine (hf X).trans (((congrArg (fun d ↦ universalSpace.vector (P _) (X.degreeShift d)) hθ).trans
    (((hg _).2 _ hX').symm.trans ((congrArg g hW).trans (map_smul g _ _)))).trans ?_)
  rw [(hg W).2 X hX]
  refine congrArg (· • _) ?_
  refine (qPow_add r _ _).symm.trans (congrArg (qPow r) ?_)
  have hs : ∑ i, ((Fin.append k (fun _ : Fin 1 ↦ l)) i : ℂ) * θ i =
      ∑ i, (k i : ℂ) * ϕ i + (l : ℂ) * β := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      rfl
  exact ((congrArg (-2 * (halfOrder r : ℂ) * ·) hs).trans (by ring)).symm

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- The state spaces of a surface beside a sphere: spanned by finitely many lines in the parts of
multidegrees of finitely many degrees. -/
theorem exists_spanning (S : DecoratedSurface r) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → Fin S.numComponents → ℤ)
      (G : ∀ j, DecoratedCobordism (sphereUnion r (n j)) S), ∀ l : ℤ,
      ∃ g : ∀ j, decoratedStateSpace P ((sphereUnion r (n j)).disjointUnion (gradingSphere r l))
          →ₗ[ℂ] decoratedStateSpace P (S.disjointUnion (gradingSphere r l)),
        (∀ j, IsStateSpaceMap P ((G j).disjointSum (gradingSphere r l).identityCylinder) (g j)) ∧
        (∀ j, LinearMap.range (g j) ≤
          multidegreePart P (S.disjointUnion (gradingSphere r l)) (Fin.append (n j) fun _ ↦ l)) ∧
        (∀ j, ∑ i, n j i + l ≠ 0 → LinearMap.range (g j) = ⊥) ∧
        ⨆ j, LinearMap.range (g j) = ⊤ := by
  obtain ⟨ι, hι, n, G, hpass, hspan⟩ := hN S
  refine ⟨ι, hι, n, G, fun l ↦ ?_⟩
  choose g hg using fun j ↦
    exists_isStateSpaceMap hP hZ hU hA ((G j).disjointSum (gradingSphere r l).identityCylinder)
  refine ⟨g, hg, fun j ↦ range_le_multidegreePart hC hU hA hS (fun ϕ ↦
      ⟨_, hpass j fun i ↦ QuotientAddGroup.mk (ϕ i),
        vector_degreeShift_sphereUnion_cast hU hP hZ hS (n j) ϕ _⟩) (hg j),
    fun j h ↦ ?_, eq_top_iff.2 ?_⟩
  · have := (sphereUnion_stateSpace hU hA hP hZ hQ hM hB h0 h1 (n j) l).2.2 h
    rw [LinearMap.range_eq_map, Subsingleton.elim (⊤ : Submodule ℂ _) ⊥, Submodule.map_bot]
  · rw [← hspan (gradingSphere r l), Submodule.span_le]
    rintro _ ⟨j, W, X, hX, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨_, (hg j W).2 X hX⟩

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- The graded spaces are finite-dimensional. -/
theorem finite_gradedStateSpace (S : DecoratedSurface r) :
    Module.Finite ℂ (gradedStateSpace P S) := by
  classical
  obtain ⟨ι, hι, n, G, hl⟩ := exists_spanning hC hU hA hP hZ hQ hM hB h0 h1 hS hN S
  have hfin : ∀ m : ℤ, Module.Finite ℂ
      (decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m)))) := fun m ↦ by
    obtain ⟨g, -, -, -, htop⟩ := hl (-m)
    have := fun j ↦ (sphereUnion_stateSpace hU hA hP hZ hQ hM hB h0 h1 (n j) (-m)).1
    refine ⟨?_⟩
    rw [← htop]
    exact Submodule.fg_iSup _ fun j ↦ Module.Finite.iff_fg.1 inferInstance
  have hsub : ∀ m ∉ Finset.univ.image fun j ↦ ∑ i, n j i,
      Subsingleton (decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m)))) := fun m hm ↦ by
    obtain ⟨g, -, -, hzero, htop⟩ := hl (-m)
    refine (Submodule.subsingleton_iff ℂ).1 (subsingleton_of_bot_eq_top
      (eq_bot_iff.2 (htop.ge.trans (iSup_le fun j ↦ ?_))).symm)
    refine (hzero j fun h ↦ hm (Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩)).le
    linarith
  refine Module.Finite.of_surjective (∑ m : ↥(Finset.univ.image fun j ↦ ∑ i, n j i),
    (DirectSum.lof ℂ ℤ (fun m ↦ decoratedStateSpace P
      (S.disjointUnion (gradingSphere r (-m)))) m.1).comp (LinearMap.proj m)) fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | of m v =>
    by_cases hm : m ∈ Finset.univ.image fun j ↦ ∑ i, n j i
    · refine ⟨Pi.single ⟨m, hm⟩ v, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨m, hm⟩
        (fun m' _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
      simp [DirectSum.lof_eq_of]
    · have := hsub m hm
      exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- In degree `m` the parts of the multidegrees with sum `m` span. -/
theorem iSup_multidegreePart (S : DecoratedSurface r) (m : ℤ) :
    ⨆ (k : Fin S.numComponents → ℤ) (_ : ∑ i, k i = m),
      multidegreePart P (S.disjointUnion (gradingSphere r (-m))) (Fin.append k fun _ ↦ -m) = ⊤ := by
  obtain ⟨ι, hι, n, G, hl⟩ := exists_spanning hC hU hA hP hZ hQ hM hB h0 h1 hS hN S
  obtain ⟨g, -, hle, hzero, htop⟩ := hl (-m)
  refine eq_top_iff.2 (htop ▸ iSup_le fun j ↦ ?_)
  by_cases h : ∑ i, n j i = m
  · exact (hle j).trans (le_iSup₂ (f := fun (k : Fin S.numComponents → ℤ) (_ : ∑ i, k i = m) ↦
      multidegreePart P (S.disjointUnion (gradingSphere r (-m))) (Fin.append k fun _ ↦ -m)) _ h)
  · exact (hzero j fun e ↦ h (by linarith)).le.trans bot_le

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- The part of degree `m` is spanned by the parts of the multidegrees with sum `m`. -/
theorem range_lof_le (S : DecoratedSurface r) (m : ℤ) :
    LinearMap.range (DirectSum.lof ℂ ℤ
        (fun m ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m)))) m) ≤
      ⨆ (k : Fin S.numComponents → ℤ) (_ : ∑ i, k i = m), gradedMultidegreePart P S k := by
  rw [LinearMap.range_eq_map, ← iSup_multidegreePart hC hU hA hP hZ hQ hM hB h0 h1 hS hN S m,
    Submodule.map_iSup]
  refine iSup_le fun k ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hk ↦ le_iSup₂_of_le k hk ?_
  subst hk
  exact le_rfl

include hP hZ hU hA in
/-- The parts of the multidegrees are independent in the graded space. -/
theorem iSupIndep_gradedMultidegreePart (S : DecoratedSurface r) :
    iSupIndep (gradedMultidegreePart P S) := by
  have h := (iSupIndep.sigma_map_lof
    (V := fun m ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m))))
    fun m ↦ iSupIndep_multidegreePart hU hA hP hZ (S.disjointUnion (gradingSphere r (-m)))).comp
    (f := fun k : Fin S.numComponents → ℤ ↦ (⟨∑ i, k i, Fin.append k fun _ ↦ -∑ i, k i⟩ :
      Σ m : ℤ, Fin (S.disjointUnion (gradingSphere r (-m))).numComponents → ℤ))
    fun k l e ↦ funext fun i ↦ ?_
  · exact h
  · have := congrArg (fun a : Σ m : ℤ, Fin (S.numComponents + 1) → ℤ ↦ a.2 (Fin.castAdd 1 i)) e
    exact (Fin.append_left k (fun _ : Fin 1 ↦ -∑ i, k i) i).symm.trans
      (Eq.trans this (Fin.append_left l (fun _ : Fin 1 ↦ -∑ i, l i) i))

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- The graded space is the direct sum of its multidegree parts. -/
theorem isInternal_gradedMultidegreePart (S : DecoratedSurface r) :
    DirectSum.IsInternal (gradedMultidegreePart P S) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R := ℂ)
    (M := gradedStateSpace P S) (A := gradedMultidegreePart P S)
    (iSupIndep_gradedMultidegreePart hU hA hP hZ S)
    ?_
  refine eq_top_of_forall_range_lof_le
    (V := fun m ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-m)))) fun m ↦ ?_
  exact (range_lof_le hC hU hA hP hZ hQ hM hB h0 h1 hS hN S m).trans
    (iSup₂_le fun k _ ↦ le_iSup (gradedMultidegreePart P S) k)

include hP hZ hC hU hA hQ hM hB h0 h1 hS hN in
/-- The maps of cobordisms keep the total degree. -/
theorem map_gradedMultidegreePart_le {S T : DecoratedSurface r} {M : DecoratedCobordism S T} {F}
    (hF : IsGradedStateSpaceMap P M F) (k : Fin S.numComponents → ℤ) :
    (gradedMultidegreePart P S k).map F ≤
      ⨆ (l : Fin T.numComponents → ℤ) (_ : ∑ i, l i = ∑ i, k i), gradedMultidegreePart P T l := by
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  obtain ⟨I, K, f, -, -, -, hFf⟩ := hF (∑ i, k i)
  exact range_lof_le hC hU hA hP hZ hQ hM hB h0 h1 hS hN T (∑ i, k i) ⟨f x, (hFf x).symm⟩

end IsStatePairing

end Canon

end
