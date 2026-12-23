import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided


noncomputable section

open PowerSeries CategoryTheory MonoidalCategory MonObj ComonObj HopfObj

universe u

namespace QuantumSl2

variable {n : ℕ}

open CompleteModule (hom)

structure RMatrixBraiding (S : HopfStructure) [MonoidalCategory CompleteModule.{u}]
    [BraidedCategory CompleteModule.{u}] where
  tmul (V W : CompleteModule.{u}) : V →ₗ[ℚ⟦X⟧] W →ₗ[ℚ⟦X⟧] (V ⊗ W : CompleteModule.{u})
  tmul_universal (V W Z : CompleteModule.{u}) (f : V →ₗ[ℚ⟦X⟧] W →ₗ[ℚ⟦X⟧] Z) :
    ∃! g : (V ⊗ W : CompleteModule.{u}) →ₗ[ℚ⟦X⟧] Z, ∀ v w, g (tmul V W v w) = f v w
  pairAction (V W : CompleteModule.{u}) :
    TensorPower 2 →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (V ⊗ W : CompleteModule.{u})
  pairAction_left (V W : CompleteModule.{u}) (g : Generator) (v : V) (w : W) :
    pairAction V W (gen 0 g) (tmul V W v w) = tmul V W ((gen 0 g : Uh) • v) w
  pairAction_right (V W : CompleteModule.{u}) (g : Generator) (v : V) (w : W) :
    pairAction V W (gen 1 g) (tmul V W v w) = tmul V W v ((gen 0 g : Uh) • w)
  smul_eq (V W : CompleteModule.{u}) (x : Uh) (t : (V ⊗ W : CompleteModule.{u})) :
    x • t = pairAction V W (S.iterComul 2 x) t
  tensorHom_tmul {V V' W W' : CompleteModule.{u}} (f : V ⟶ V') (g : W ⟶ W') (v : V) (w : W) :
    hom (f ⊗ₘ g) (tmul V W v w) = tmul V' W' (hom f v) (hom g w)
  unitEquiv : ℚ⟦X⟧ ≃ₗ[ℚ⟦X⟧] (𝟙_ CompleteModule.{u} : CompleteModule.{u})
  unit_smul (x : Uh) (c : ℚ⟦X⟧) : ∃ e : ℚ⟦X⟧,
    S.iterComul 0 x = algebraMap ℚ⟦X⟧ _ e ∧ x • unitEquiv c = unitEquiv (e * c)
  associator_tmul (U V W : CompleteModule.{u}) (a : U) (b : V) (c : W) :
    hom (α_ U V W).hom (tmul _ W (tmul U V a b) c) =
      tmul U _ a (tmul V W b c)
  leftUnitor_tmul (V : CompleteModule.{u}) (c : ℚ⟦X⟧) (v : V) :
    hom (λ_ V).hom (tmul _ V (unitEquiv c) v) = c • v
  rightUnitor_tmul (V : CompleteModule.{u}) (c : ℚ⟦X⟧) (v : V) :
    hom (ρ_ V).hom (tmul V _ v (unitEquiv c)) = c • v
  braiding_tmul (V W : CompleteModule.{u}) (v : V) (w : W) :
    hom (β_ V W).hom (tmul V W v w) = pairAction W V (rMatrix 1 0) (tmul W V w v)

structure Transmutation (S : HopfStructure) [MonoidalCategory CompleteModule.{u}]
    [BraidedCategory CompleteModule.{u}] (B : RMatrixBraiding S) where
  obj : CompleteModule.{u}
  [hopf : HopfObj obj]
  toUh : obj ≃ₗ[ℚ⟦X⟧] Uh
  toUh_smul (x : Uh) (a : obj) : toUh (x • a) = S.adjointAction x (toUh a)
  leftMul : TensorPower 2 →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (obj ⊗ obj : CompleteModule.{u})
  leftMul_tmul (i : Fin 2) (g : Generator) (a b : obj) : leftMul (gen i g) (B.tmul _ _ a b) =
    if i = 0 then B.tmul _ _ (toUh.symm (gen 0 g * toUh a)) b
    else B.tmul _ _ a (toUh.symm (gen 0 g * toUh b))
  twist : TensorPower 2 →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (obj ⊗ obj : CompleteModule.{u})
  twist_tmul (i : Fin 2) (g : Generator) (a b : obj) : twist (gen i g) (B.tmul _ _ a b) =
    if i = 0 then B.tmul _ _ a (toUh.symm (S.adjointAction (gen 0 g) (toUh b)))
    else B.tmul _ _ (toUh.symm (toUh a * (S.antipode (gen 0 g)).unop)) b
  mul_tmul (a b : obj) : toUh (hom μ[obj] (B.tmul _ _ a b)) = toUh a * toUh b
  one_eq : toUh (hom η[obj] (B.unitEquiv 1)) = 1
  counit_eq (a : obj) : S.iterComul 0 (toUh a) =
    algebraMap ℚ⟦X⟧ _ (B.unitEquiv.symm (hom ε[obj] a))
  comul_eq (a : obj) : hom Δ[obj] a = twist (rMatrix 0 1)
    (leftMul (S.iterComul 2 (toUh a)) (B.tmul _ _ (toUh.symm 1) (toUh.symm 1)))
  antipode_eq (a : obj) : toUh (hom 𝒮[obj] a) = S.twistedAntipode (toUh a)

end QuantumSl2

end
