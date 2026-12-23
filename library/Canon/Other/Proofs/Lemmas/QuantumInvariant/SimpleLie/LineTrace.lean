import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LinePower

/-!
# Coloured numbers are traces of closed words

When the colours are objects of a ribbon category of modules whose braiding and twist are those of
the R-matrix, the number of a coloured closed braid is the scalar trace of the word, read
backwards, on the line of the colours: the right factor of a product of braids acts first.

## Main results

* `Canon.LusztigSpecialisation.ofWord_reverse_comp_toPower`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_endScalar_catTrace`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

open SlicedTangle (swapAt length_swapAt)
open BraidLine (cross act top)
open CableFormula (natLetters)
open BraidGroup (ofWord)

universe u w

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type w} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))} [P.IsMonoidal]
  [BraidedCategory P.FullSubcategory] {J : Type*} {X : J → P.FullSubcategory}
  {M : Type*} [AddCommGroup M] [Module k M]

/-- The braid of a word read backwards acts on the line in the power as the word does on the
line. -/
theorem ofWord_reverse_comp_toPower [Module (LusztigSpecialisation D ζ) M]
    [IsScalarTower k (LusztigSpecialisation D ζ) M]
    (ι : ∀ a, (X a).obj →ₗ[LusztigSpecialisation D ζ] M)
    {R : M ⊗[k] M →ₗ[k] M ⊗[k] M} (hR : IsRMatrixAction D ζ s word M M R)
    (hβ : ∀ a b, IsRMatrixCommutor D ζ s word (X a).obj (X b).obj
      (β_ (X a) (X b)).hom.hom.hom.hom.hom)
    {n : ℕ} (ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, M))ˣ)
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, M)) =
      pairMap ((TensorProduct.comm k M M).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i)) :
    ∀ (u : BraidWord n) (L : List J), L.length = n →
      (ρ (ofWord u.reverse) : Module.End k _) ∘ₗ
          toPower P X (fun a => (ι a).restrictScalars k) n L =
        toPower P X (fun a => (ι a).restrictScalars k) n (top L (natLetters u)) ∘ₗ
          (act X L (natLetters u)).hom.hom.hom.hom
  | [], L, _ => by rw [List.reverse_nil, BraidGroup.ofWord_nil, map_one]; rfl
  | (i, o) :: u, L, hL => by
    have ih := ofWord_reverse_comp_toPower ι hR hβ ρ hρ u (swapAt L i) (by simpa using hL)
    obtain ⟨h₁, h₂⟩ := pairMap_comp_toPower ι hR hβ n L hL (BraidGroup.left i) (BraidGroup.right i)
      (EnhancedYangBaxterOperator.left_ne_right i) rfl
    rw [← hρ i] at h₁ h₂
    have hone : (ρ (ofWord [(i, o)]) : Module.End k _) ∘ₗ
        toPower P X (fun a => (ι a).restrictScalars k) n L =
          toPower P X (fun a => (ι a).restrictScalars k) n (swapAt L i) ∘ₗ
            (cross X L i o).hom.hom.hom.hom := by
      cases o
      · rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, mul_one, cond_false, map_inv]
        refine (congrArg (_ ∘ₗ ·) h₂.symm).trans ?_
        rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, Units.inv_mul]
        rfl
      · rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, mul_one, cond_true]
        exact h₁
    rw [List.reverse_cons, BraidGroup.ofWord_append, map_mul, Units.val_mul,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, hone, ← LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc]
    rfl

omit [Fintype I] [BraidedCategory P.FullSubcategory] in
/-- The pivots of the colours at the places of the power are `K_2ρ` on the line. -/
theorem map_colouredPivot_eq (hD : D.IsFiniteType) [DecidableEq J] :
    ∀ (n : ℕ) (f : Fin n → J),
      PiTensorProduct.map (fun p => colouredPivot D ζ (fun j => (X j).obj) (f p)) =
        toPower P X (fun a => LinearMap.single k (fun j => (X j).obj) a) n (List.ofFn f) ∘ₗ
          (tensorList X (List.ofFn f)).obj.action (pivotalElement D ζ) ∘ₗ
          fromPower P X (fun a => LinearMap.proj a) n (List.ofFn f) := by
  have hcp : ∀ (a : J) (v : ∀ j, (X j).obj), colouredPivot D ζ (fun j => (X j).obj) a v =
      LinearMap.single k (fun j => (X j).obj) a ((X a).obj.action (pivotalElement D ζ) (v a)) :=
    fun a v => (colouredPivot_apply a v).trans (by congr)
  suffices key : ∀ (n : ℕ) (f : Fin n → J) (L : List J), List.ofFn f = L →
      PiTensorProduct.map (fun p => colouredPivot D ζ (fun j => (X j).obj) (f p)) =
        toPower P X (fun a => LinearMap.single k (fun j => (X j).obj) a) n L ∘ₗ
          (tensorList X L).obj.action (pivotalElement D ζ) ∘ₗ
          fromPower P X (fun a => LinearMap.proj a) n L from fun n f => key n f _ rfl
  intro n
  induction n with
  | zero =>
    intro f L hL
    obtain rfl : L = [] := hL.symm.trans List.ofFn_zero
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    show PiTensorProduct.map _ (PiTensorProduct.tprod k v) = LinearMap.toSpanSingleton k
      (⨂[k] _ : Fin 0, ∀ j, (X j).obj) (PiTensorProduct.tprod k Fin.elim0)
      ((𝟙_ (FinDimModule k (LusztigSpecialisation D ζ))).action (pivotalElement D ζ)
        (PiTensorProduct.lift (MultilinearMap.constOfIsEmpty k _ (1 : k))
          (PiTensorProduct.tprod k v)))
    rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod]
    show _ = (Coalgebra.counit (R := k) (pivotalElement D ζ) * 1) • PiTensorProduct.tprod k _
    rw [(isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD).isGroupLikeElem.counit_eq_one,
      mul_one, one_smul]
    exact congrArg _ (funext fun p => p.elim0)
  | succ n ih =>
    intro f L hL
    rw [List.ofFn_succ] at hL
    subst hL
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    have h := LinearMap.congr_fun (ih (fun i => f i.succ) _ rfl)
      (PiTensorProduct.tprod k (Fin.tail v))
    rw [PiTensorProduct.map_tprod] at h
    show PiTensorProduct.map _ (PiTensorProduct.tprod k v) =
      (show (X (f 0)).obj ⊗[k] (tensorList X (List.ofFn fun i => f i.succ)).obj →ₗ[k]
        ⨂[k] _ : Fin (n + 1), ∀ j, (X j).obj from
          consTensor n ∘ₗ TensorProduct.map (LinearMap.single k (fun j => (X j).obj) (f 0))
            (toPower P X _ n _))
        ((MonoidalCategoryStruct.tensorObj (X (f 0)).obj
          (tensorList X (List.ofFn fun i => f i.succ)).obj).action
          (pivotalElement D ζ)
          (TensorProduct.map (LinearMap.proj (f 0)) (fromPower P X _ n _)
            (unconsTensor n (PiTensorProduct.tprod k v))))
    rw [unconsTensor_tprod, TensorProduct.map_tmul, tmul_smul_pivotal hD, PiTensorProduct.map_tprod]
    show _ = consTensor n (_ ⊗ₜ[k] _)
    refine Eq.trans ?_ (congrArg (fun z => consTensor n
      (LinearMap.single k (fun j => (X j).obj) (f 0)
        ((X (f 0)).obj.action (pivotalElement D ζ) (v 0 (f 0))) ⊗ₜ[k] z)) h)
    rw [consTensor_tmul_tprod]
    refine congrArg _ (funext fun p => Fin.cases ?_ (fun i => ?_) p)
    · rw [Fin.cons_zero]; exact hcp _ _
    · rw [Fin.cons_succ]; rfl

variable [IsClosedUnderRightDuals P]

attribute [local instance] DualClosed.rightRigidCategory

/-- **A coloured number is the trace of a closed word** on the line of its colours. -/
theorem IsColouredInvariant.eq_endScalar_catTrace (hD : D.IsFiniteType)
    [RibbonCategory P.FullSubcategory] [HasScalarEnd_o k (𝟙_ P.FullSubcategory)]
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    {n : ℕ} {w : BraidWord n} {f : Fin n → J} {x : k}
    (h : IsColouredInvariant D ζ s (fun j => (X j).obj) (ofWord w) f x)
    (hv : top (List.ofFn f) (natLetters w.reverse) = List.ofFn f) :
    x = endScalar k (X := 𝟙_ P.FullSubcategory)
      (catTrace (act X (List.ofFn f) (natLetters w.reverse) ≫
        eqToHom (congrArg (tensorList X) hv))) := by
  classical
  obtain ⟨-, hfin, -, -, word', R, ρ, hR', hρ, rfl⟩ := h.exists_eq_trace
  have := hfin
  obtain ⟨_, ⟨hs, hw, -⟩, -⟩ := hβ (𝟙_ P.FullSubcategory) (𝟙_ P.FullSubcategory)
  obtain ⟨-, -, hM, -, -⟩ := id hR'
  have hR := isRMatrixAction_rMatrixOperator hD hw hM hM hs
  obtain rfl := hR'.eq_of_isFiniteType hD hR
  let ι : ∀ a, (X a).obj →ₗ[LusztigSpecialisation D ζ] ∀ j, (X j).obj :=
    LinearMap.single (LusztigSpecialisation D ζ) fun j => (X j).obj
  set L := List.ofFn f
  set F := act X L (natLetters w.reverse) ≫ eqToHom (congrArg (tensorList X) hv)
  let g : (tensorList X L).obj →ₗ[k] (tensorList X L).obj := F.hom.hom.hom.hom
  have hmove : (ρ (ofWord w) : Module.End k _) ∘ₗ
      toPower P X (fun a => (ι a).restrictScalars k) n L =
        toPower P X (fun a => (ι a).restrictScalars k) n L ∘ₗ g := by
    have key : ∀ (T : List J) (e : T = L) (a : tensorList X L ⟶ tensorList X T),
        toPower P X (fun a => (ι a).restrictScalars k) n T ∘ₗ a.hom.hom.hom.hom =
          toPower P X (fun a => (ι a).restrictScalars k) n L ∘ₗ
            (a ≫ eqToHom (congrArg (tensorList X) e)).hom.hom.hom.hom := by
      intro T e a
      subst e
      rw [eqToHom_refl, Category.comp_id]
    have h := ofWord_reverse_comp_toPower ι hR (fun a b => hβ _ _) ρ hρ w.reverse L
      (List.length_ofFn (f := f))
    rw [List.reverse_reverse] at h
    exact h.trans (key _ hv _)
  let K : (tensorList X L).obj →ₗ[k] (tensorList X L).obj :=
    (tensorList X L).obj.action (pivotalElement D ζ)
  rw [endScalar_unit_fullSubcategory P, catTrace_apply_one_eq_trace P hD (hβ _ _) (hθ _),
    map_colouredPivot_eq hD n f, Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
  refine (congrArg (fun T => LinearMap.trace k _ (T ∘ₗ (K ∘ₗ _))) hmove).trans ?_
  rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  refine Eq.trans (congrArg _ ?_) (LinearMap.trace_comp_comm' K g)
  refine LinearMap.ext fun z => congrArg (fun y => g (K y)) ?_
  exact fromPower_toPower (fun a y => Pi.single_eq_same (M := fun j => (X j).obj) a y) n L
    List.length_ofFn z

end Canon.LusztigSpecialisation

end
