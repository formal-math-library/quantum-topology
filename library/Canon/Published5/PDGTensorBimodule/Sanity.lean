/-
Tests for the tensor product of p-DG bimodules.
-/
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.Published5.PDGTensorAssoc
import Canon.Lemmas.Published5.PDGTensorFlat
import Canon.Published5.PDGTensor.Sanity
import Canon.Published5.PDGTensorBimodule

/-!
# Tests for the tensor product of p-DG bimodules

The two actions, the degrees and the differential are those of the source, and balanced pairings
factor uniquely through the tensor product.  Tensoring with `A` over `A` changes nothing, and
tensoring a module with `X ⊗_B Y` is tensoring with `Y` and then with `X`.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

namespace TensorBimoduleSanity

open TensorSanity

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B C : Alg k p δ}
  (X : Bimodule A B) (Y : Bimodule B C)

/-- The vector `x ⊗ y` of `X ⊗_B Y`. -/
def pure (x : X.carrier) (y : Y.carrier) : (tensorBimodule X Y).carrier :=
  tmul X (left Y) x y

/-- Law. In `X ⊗_B Y` one has `x b ⊗ y = x ⊗ b y`. -/
theorem tensorBimodule_relation (b : B.carrier) (x : X.carrier) (y : Y.carrier) :
    pure X Y (ract X x b) y = pure X Y x (lact Y b y) :=
  (tensor_relations X (left Y) 1 b x y).1

/-- Value. The left action is on the left factor, the right action on the right factor. -/
theorem tensorBimodule_actions (a : A.carrier) (c : C.carrier) (x : X.carrier) (y : Y.carrier) :
    lact (tensorBimodule X Y) a (pure X Y x y) = pure X Y (lact X a x) y ∧
      ract (tensorBimodule X Y) (pure X Y x y) c = pure X Y x (ract Y y c) :=
  ⟨inl_smul_tmulBimodule a x y, inr_smul_tmulBimodule c x y⟩

/-- Value. The differential is `∂ (x ⊗ y) = ∂ x ⊗ y + x ⊗ ∂ y`, and degrees add. -/
theorem tensorBimodule_degree {i j : ℤ} {x : X.carrier} {y : Y.carrier} (hx : x ∈ X.grading i)
    (hy : y ∈ Y.grading j) :
    (tensorBimodule X Y).d (pure X Y x y) = pure X Y (X.d x) y + pure X Y x (Y.d y) ∧
      pure X Y x y ∈ (tensorBimodule X Y).grading (i + j) :=
  ⟨rfl, tmul_mem (N := left Y) hx hy⟩

/-- Property. Maps of bimodules out of `X ⊗_B Y` are the balanced pairings that are linear over `A`
and `C`, add degrees and obey the Leibniz rule. -/
theorem tensorBimodule_universal {Z : Bimodule A C}
    (f : X.carrier →ₗ[k] Y.carrier →ₗ[k] Z.carrier) :
    (∃! g : tensorBimodule X Y ⟶ Z, ∀ x y, g.toLinearMap (pure X Y x y) = f x y) ↔
      (∀ b x y, f (ract X x b) y = f x (lact Y b y)) ∧
        ((∀ a x y, f (lact X a x) y = lact Z a (f x y)) ∧
          ∀ c x y, f x (ract Y y c) = ract Z (f x y) c) ∧
            (∀ i j, ∀ x ∈ X.grading i, ∀ y ∈ Y.grading j, f x y ∈ Z.grading (i + j)) ∧
              ∀ x y, Z.d (f x y) = f (X.d x) y + f x (Y.d y) := by
  refine ⟨fun ⟨g, hg, _⟩ => ⟨fun b x y => ?_, ⟨fun a x y => ?_, fun c x y => ?_⟩,
    fun i j x hx y hy => ?_, fun x y => ?_⟩, fun ⟨hB, ⟨hA, hC⟩, hdeg, hd⟩ => ?_⟩
  · rw [← hg, ← hg, tensorBimodule_relation]
  · rw [← hg, ← hg, ← (tensorBimodule_actions X Y a 1 x y).1]
    exact g.toLinearMap.map_smul (inl A (opposite C) a) _
  · rw [← hg, ← hg, ← (tensorBimodule_actions X Y 1 c x y).2]
    exact g.toLinearMap.map_smul (inr A (opposite C) (op c)) _
  · exact hg x y ▸ g.map_mem _ _ (tensorBimodule_degree X Y hx hy).2
  · exact (congrArg Z.d (hg x y)).symm.trans ((g.map_d _).symm.trans
      ((map_add g.toLinearMap _ _).trans (congrArg₂ (· + ·) (hg _ y) (hg x _))))
  · let g : tensor X (left Y) ⟶ left Z := tensorDesc f hB hA hdeg fun x y => (hd x y).symm
    let g' : (tensorBimodule X Y).carrier →ₗ[k] Z.carrier := tensorLift f hB
    refine ⟨{ toLinearMap :=
                { toFun := g'
                  map_add' := g'.map_add
                  map_smul' := map_smul_of_inl_inr g' (fun a => LinearMap.congr_fun
                    (tensorBimodule_ext (f := g' ∘ₗ Algebra.lsmul k k _ (inl A (opposite C) a))
                      (g := Algebra.lsmul k k Z.carrier (inl A (opposite C) a) ∘ₗ g')
                      fun x y => ?_)) fun c => LinearMap.congr_fun
                    (tensorBimodule_ext (f := g' ∘ₗ Algebra.lsmul k k _ (inr A (opposite C) c))
                      (g := Algebra.lsmul k k Z.carrier (inr A (opposite C) c) ∘ₗ g')
                      fun x y => ?_) }
              map_mem := g.map_mem
              map_d := g.map_d }, fun _ _ => rfl, fun h hh => ?_⟩
    · exact (congrArg g' (tensorBimodule_actions X Y a 1 x y).1).trans (hA a x y)
    · exact (congrArg g' (tensorBimodule_actions X Y 1 c.unop x y).2).trans (hC c.unop x y)
    · exact Mod.hom_ext fun z => LinearMap.congr_fun (tensorBimodule_ext
        (f := h.toLinearMap.restrictScalars k) (g := g') hh) z

/-- The map `a ⊗ x ↦ a x`. -/
def unitMap (X : Bimodule A B) : (tensorBimodule (regularBimodule A) X).carrier →ₗ[k] X.carrier :=
  let g := Mod.Hom.base (regularIso (left X)).hom
  g

/-- Its values. -/
theorem unitMap_pure (X : Bimodule A B) (a : A.carrier) (x : X.carrier) :
    unitMap X (pure (regularBimodule A) X a x) = lact X a x :=
  rfl

/-- It is linear over `A`. -/
theorem unitMap_inl (X : Bimodule A B) (a : A.carrier)
    (z : (tensorBimodule (regularBimodule A) X).carrier) :
    unitMap X (inl A (opposite B) a • z) = inl A (opposite B) a • unitMap X z := by
  refine LinearMap.congr_fun (tensorBimodule_ext
    (f := unitMap X ∘ₗ Algebra.lsmul k k _ (inl A (opposite B) a))
    (g := Algebra.lsmul k k X.carrier (inl A (opposite B) a) ∘ₗ unitMap X)
    fun (c : A.carrier) x => ?_) z
  have h₁ : inl A (opposite B) a • pure (regularBimodule A) X c x =
      pure (regularBimodule A) X (a * c) x :=
    (tensorBimodule_actions (regularBimodule A) X a 1 c x).1.trans
      (congrArg (pure (regularBimodule A) X · x) (regularBimodule_actions a c 1).1)
  have h₂ : lact X (a * c) x = inl A (opposite B) a • lact X c x :=
    (congrArg (· • x) (map_mul (inl A (opposite B)) a c)).trans (mul_smul _ _ x)
  change unitMap X (inl A (opposite B) a • pure (regularBimodule A) X c x) =
    inl A (opposite B) a • unitMap X (pure (regularBimodule A) X c x)
  rw [h₁, unitMap_pure, unitMap_pure, h₂]

/-- It is linear over `B`. -/
theorem unitMap_inr (X : Bimodule A B) (b : (opposite B).carrier)
    (z : (tensorBimodule (regularBimodule A) X).carrier) :
    unitMap X (inr A (opposite B) b • z) = inr A (opposite B) b • unitMap X z := by
  refine LinearMap.congr_fun (tensorBimodule_ext
    (f := unitMap X ∘ₗ Algebra.lsmul k k _ (inr A (opposite B) b))
    (g := Algebra.lsmul k k X.carrier (inr A (opposite B) b) ∘ₗ unitMap X)
    fun (c : A.carrier) x => ?_) z
  have h₁ : inr A (opposite B) b • pure (regularBimodule A) X c x =
      pure (regularBimodule A) X c (inr A (opposite B) b • x) :=
    (tensorBimodule_actions (regularBimodule A) X 1 b.unop c x).2
  have h₂ : lact X c (inr A (opposite B) b • x) = inr A (opposite B) b • lact X c x :=
    (bimodule_assoc X c b.unop 1 x).1.symm
  change unitMap X (inr A (opposite B) b • pure (regularBimodule A) X c x) =
    inr A (opposite B) b • unitMap X (pure (regularBimodule A) X c x)
  rw [h₁, unitMap_pure, unitMap_pure, h₂]

/-- Value. Tensoring a bimodule with `A` over `A` changes nothing. -/
theorem tensorBimodule_regularBimodule (X : Bimodule A B) :
    Nonempty (tensorBimodule (regularBimodule A) X ≅ X) := by
  let e := regularIso (left X)
  let f : tensorBimodule (regularBimodule A) X ⟶ X :=
    { toLinearMap :=
        { toFun := unitMap X
          map_add' := (unitMap X).map_add
          map_smul' := map_smul_of_inl_inr (unitMap X) (unitMap_inl X) (unitMap_inr X) }
      map_mem := e.hom.map_mem
      map_d := e.hom.map_d }
  have hf : Function.Bijective f.toLinearMap := Function.bijective_iff_has_inverse.2
    ⟨e.inv.toLinearMap, fun z => congrArg (fun f => f.toLinearMap z) e.hom_inv_id,
      fun x => congrArg (fun f => f.toLinearMap x) e.inv_hom_id⟩
  have := Mod.isIso_of_bijective f hf
  exact ⟨asIso f⟩

/-- Property. There is an isomorphism `(X ⊗_B Y) ⊗_C N ≅ X ⊗_B (Y ⊗_C N)`, natural in `N`, that
takes `(x ⊗ y) ⊗ n` to `x ⊗ (y ⊗ n)`. -/
theorem tensorBimodule_assoc : ∃ e : tensorFunctor.obj (tensorBimodule X Y) ≅
      tensorFunctor.obj Y ⋙ tensorFunctor.obj X,
    ∀ N x y n, (e.hom.app N).toLinearMap (tmul (tensorBimodule X Y) N (pure X Y x y) n) =
      tmul X (tensor Y N) x (tmul Y N y n) :=
  ⟨tensorTensorIso X Y, fun _ _ _ _ => rfl⟩

end TensorBimoduleSanity

end Published5.PDG

end
