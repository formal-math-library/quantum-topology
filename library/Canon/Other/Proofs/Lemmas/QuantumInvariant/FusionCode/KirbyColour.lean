import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Carrier
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The Kirby colour of the centre as induced objects

In the centre of a spherical fusion category the simple objects, weighted by their dimensions,
have the class of the objects induced from the simples of the category, weighted by theirs. So
the weighted sum over colourings of a closed braid by simples of the centre is the one over
colourings by induced objects.

## Main results

* `Canon.DrinfeldCenter.sum_qdim_mul_finrank_induced`
* `Canon.DrinfeldCenter.colouringSum_closeUp_eq_sum_induced`
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.DrinfeldCenter

attribute [local instance 10000] RibbonCategory.pivotalCategory

universe w v u i

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Abelian A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A]
  [PivotalCategory A] [IsSpherical A] [IsFusionCategory k A]
  [IsFusionCategory k (DrinfeldCenter A)] [RibbonCategory (DrinfeldCenter A)]
  (hpiv : ∀ X : DrinfeldCenter A,
    (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom)
  {ι : Type i} [Fintype ι] {s : ι → A} (hs : IsSplittingFamily k s) {u : ι} {e : s u ≅ 𝟙_ A}
  (hu : qdim k (s u) = 1) {I : ι → DrinfeldCenter A} {inc : ∀ a, s a ⟶ (I a).1}
  {prj : ∀ a, (I a).1 ⟶ s a}
  (hI : ∀ a, IsInduced hs e (fun j => PivotalCategory.pivotalIso (s j))
    (fun j => qdim k (s j)) (s a) (I a) (inc a) (prj a))

section Class

omit [IsAlgClosed k] [IsSpherical A] [Abelian A] [MonoidalPreadditive A] [Linear k A]
  [MonoidalLinear k A] [IsFusionCategory k A] [IsFusionCategory k (DrinfeldCenter A)] in
include hpiv in
/-- A ribbon structure of the centre with the inherited pivotal isomorphisms has the inherited
pivotal structure. -/
theorem pivotalCategory_ribbon :
    (RibbonCategory.pivotalCategory : PivotalCategory (DrinfeldCenter A)) = pivotalCategory := by
  have : ∀ {P Q : PivotalCategory (DrinfeldCenter A)}, P.pivotalIso = Q.pivotalIso → P = Q := by
    rintro ⟨p, _, _⟩ ⟨q, _, _⟩ rfl
    rfl
  exact this (funext fun X => Iso.ext (hom_ext (hpiv X)))

omit [IsAlgClosed k] [IsSpherical A] in
include hpiv in
/-- With the ribbon structure of the centre an object has the dimension of its underlying
object. -/
theorem qdim_ribbon (X : DrinfeldCenter A) : qdim k X = qdim k X.1 := by
  have hP := pivotalCategory_ribbon hpiv
  rw [show qdim k X = @qdim k _ (DrinfeldCenter A) _ _ _ _ _ _ pivotalCategory X by rw [← hP]]
  exact qdim_center X

include hpiv hu hI in
/-- The dimensions of the simples of `A`, weighted by their multiplicities in an object of the
centre seen through induction, sum to the dimension of the object. -/
theorem sum_qdim_mul_finrank_induced (X : DrinfeldCenter A) :
    ∑ a, qdim k (s a) * (finrank k (X ⟶ I a) : k) = qdim k X := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter A)
  have h1 : 𝟙 (𝟙_ A) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ A)).1 (by simp [h]))
  rw [qdim_ribbon hpiv, hs.qdim_eq_sum_finrank X.1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [GrothendieckRing.finrank_hom_comm k, ((hI a).homEquiv h1
    (fun j => rightQuantumTrace_pivotalIso_inv (s j))
    (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit) X).finrank_eq, mul_comm]

end Class

section Colouring

variable [Finite (SimpleClass (DrinfeldCenter A))]
  [∀ W : SimpleClass (DrinfeldCenter A), HasScalarEnd_o k W.rep]

open BraidWord SlicedTangle BraidLine CableFormula

include hpiv hu hI in
/-- **The weighted sum over colourings of a closed braid by simples of the centre is the one by
induced objects.** -/
theorem colouringSum_closeUp_eq_sum_induced
    [IsFiniteSemisimpleSpherical k (DrinfeldCenter A)] {m n : ℕ} (f : Fin (n + 1) → Fin m)
    (hf : Function.Surjective f) (w : BraidWord (n + 1))
    (h : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = f q → (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q)
    (hd : (closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _
      h)).IsComponentLabelled) :
    colouringSum k (DrinfeldCenter A) _ hd =
      ∑ a : Fin m → ι, (∏ l, qdim k (s (a l))) * endScalar k (X := 𝟙_ (DrinfeldCenter A))
        ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _ h)).eval
          (fun l => I (a l)) (noCouponMap fun l => I (a l))) := by
  classical
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter A))
  let v : List (ℕ × Bool) := natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))
  let L : List (Fin m) := List.ofFn (f ∘ Fin.rev)
  have htop : top L v = L := (top_ofFn_natLetters _ _).trans (congrArg List.ofFn h)
  have hL : upEnds (f ∘ Fin.rev) = L.map (·, true) := upEnds_eq_map _
  have htop' : top (upEnds (f ∘ Fin.rev)) v = upEnds (f ∘ Fin.rev) := by
    rw [top_natLetters, h]
  have hev : ∀ F : Fin m → DrinfeldCenter A, endScalar k (X := 𝟙_ (DrinfeldCenter A))
      ((closeUp (cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m)) (f ∘ Fin.rev) _ h)).eval F
        (noCouponMap F)) = closedTrace k F htop := fun F => by
    rw [endScalar_eval_closeUp F _ _ h htop',
      closedTrace_congr rfl hL rfl htop' (by rw [top_map, htop]),
      closedTrace_map (endObject F) (·, true) htop]
    rfl
  unfold colouringSum
  simp only [hev]
  refine (sum_prod_mul_closedTrace_eq (isCompleteSimpleFamily_rep k)
    (fun y hy => by
      have := add_two_le_of_mem_natLetters hy
      simp [L]
      omega)
    htop (fun b => ?_) (fun i j b hi hj => ?_) I (fun a => qdim k (s a))
    (fun W => qdim k W.rep)
    (fun W => sum_qdim_mul_finrank_induced hpiv hs hu hI W.rep)).symm
  · obtain ⟨p, rfl⟩ := hf b
    exact (List.mem_ofFn' _ _).2 ⟨p.rev, by simp⟩
  · obtain ⟨hi', hi⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', hj⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [L, List.length_ofFn] at hi' hj'
    simp only [L, List.getElem_ofFn, Function.comp_apply] at hi hj
    obtain ⟨N, hN⟩ := (hcyc _ _ (hi.trans hj.symm)).exists_nat_pow_eq
    exact ⟨N, by simpa [hN] using posPerm_inv_pow_rev w N (Fin.rev ⟨i, hi'⟩)⟩

end Colouring

end Canon.DrinfeldCenter
