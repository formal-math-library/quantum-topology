import Canon.Other.Proofs.Lemmas.StableHomotopy.AdjointPaths
import Canon.Other.Proofs.Lemmas.StableHomotopy.InducedMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.ReverseLoop
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum

/-!
# Suspending and looping gives back a spectrum

The loop at the end of the mapping paths of the adjoint structure maps is a stable equivalence: on
stable homotopy it is the point up to sign. So forgetting the action after twisting is isomorphic
to the identity of the stable homotopy category, twisting is faithful there, multiples of loops
multiply stable homotopy, and a class killed by such a multiple has values killed by it.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum}

/-- A class at equal levels, read through the identification of the levels. -/
theorem mk_levelCast {k : ℤ} {i j m : ℕ} (e : i = j) (h : (m : ℤ) = i + k) (h' : (m : ℤ) = j + k)
    (f : Ω^ (Fin m) (E.space i) (E.base i)) :
    StableHomotopyGroup.mk (⟨j, m, h', ⟨(E.levelCast e).comp f.1, fun y hy =>
      (congrArg (E.levelCast e) (f.2 y hy)).trans (E.levelCast_base e)⟩⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨i, m, h, f⟩ := by
  subst e; rfl

/-- Reversing the first coordinate of a loop negates its class. -/
theorem mk_flipLoop {k : ℤ} {n m : ℕ} (h : ((m + 2 : ℕ) : ℤ) = n + k)
    (f : Ω^ (Fin (m + 2)) (E.space n) (E.base n)) :
    StableHomotopyGroup.mk (⟨n, m + 2, h, flipLoop 0 f⟩ : E.Representative k) =
      -StableHomotopyGroup.mk ⟨n, m + 2, h, f⟩ := by
  rw [eq_neg_iff_add_eq_zero]
  let q : HomotopyGroup.Pi (m + 2) (E.space n) (E.base n) := Quotient.mk _ f
  have e : StableHomotopyGroup.mk (⟨n, m + 2, h, flipLoop 0 f⟩ : E.Representative k) =
      stageClass h q⁻¹ := by
    refine Eq.trans ?_ (congrArg (stageClass h) (HomotopyGroup.inv_spec (i := 0)).symm)
    refine congrArg (fun g => StableHomotopyGroup.mk (⟨n, m + 2, h, g⟩ : E.Representative k))
      (GenLoop.ext _ _ fun y => ?_)
    show f (flipCoord 0 y) = f _
    refine congrArg f (funext fun i => ?_)
    by_cases hi : i = 0
    · subst hi; simp [flipCoord]
    · simp [flipCoord, hi]
  rw [e]
  exact (stageClass_mul h _ _).symm.trans
    ((congrArg (stageClass h) (inv_mul_cancel q)).trans (stageClass_one h))

/-- A suspended loop with its new coordinate last, and perhaps reversed, has the class of the loop
or its negative. -/
theorem mk_rotated_eq_or_neg {k : ℤ} {n m : ℕ} (h : ((m + 2 : ℕ) : ℤ) = (n + 1 : ℕ) + k)
    (h' : ((m + 1 : ℕ) : ℤ) = n + k) (x : Ω^ (Fin (m + 1)) (E.space n) (E.base n))
    (g : Ω^ (Fin (m + 2)) (E.space (n + 1)) (E.base (n + 1)))
    (hg : ∀ y, g y = E.structureMap n (flipTime n (y (Fin.last (m + 1))), x (Fin.init y))) :
    StableHomotopyGroup.mk (⟨n + 1, m + 2, h, g⟩ : E.Representative k) =
        StableHomotopyGroup.mk ⟨n, m + 1, h', x⟩ ∨
      StableHomotopyGroup.mk (⟨n + 1, m + 2, h, g⟩ : E.Representative k) =
        -StableHomotopyGroup.mk ⟨n, m + 1, h', x⟩ := by
  have hs : StableHomotopyGroup.mk (⟨n + 1, m + 2, h, E.suspendLoop x⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n, m + 1, h', x⟩ :=
    (Quot.sound (Step.suspend (⟨n, m + 1, h', x⟩ : E.Representative k))).symm
  let π : Equiv.Perm (Fin (m + 2)) := (finRotate (m + 2)).symm
  have h0 : π 0 = Fin.last (m + 1) := (Equiv.symm_apply_eq _).2 finRotate_last.symm
  have hsucc : ∀ i : Fin (m + 1), π i.succ = i.castSucc := fun i =>
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
  have htail : ∀ y : Fin (m + 2) → I, Fin.tail (y ∘ π) = Fin.init y := fun y =>
    funext fun i => congrArg y (hsucc i)
  have hfn : flipTime n = id ∨ flipTime n = σ := by
    clear hg g x h h' hs
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rcases ih with e | e
      · exact .inr (funext fun t => congrArg σ (congrFun e t))
      · exact .inl (funext fun t => (congrArg σ (congrFun e t)).trans (unitInterval.symm_symm t))
  obtain ⟨L, hL, hLs⟩ : ∃ L, g = permLoop π L ∧
      (L = E.suspendLoop x ∨ L = flipLoop 0 (E.suspendLoop x)) := by
    rcases hfn with e | e
    · refine ⟨_, GenLoop.ext _ _ fun y => ?_, .inl rfl⟩
      rw [hg, e]
      show _ = E.structureMap n ((y ∘ π) 0, x (Fin.tail (y ∘ π)))
      rw [Function.comp_apply, h0, htail, id]
    · refine ⟨_, GenLoop.ext _ _ fun y => ?_, .inr rfl⟩
      rw [hg, e]
      show _ = E.structureMap n ((flipCoord 0 (y ∘ π)) 0, x (Fin.tail (flipCoord 0 (y ∘ π))))
      have hf : flipCoord 0 (y ∘ π) = Function.update (y ∘ π) 0 (σ ((y ∘ π) 0)) := rfl
      rw [hf, Function.update_self, Fin.tail_update_zero, Function.comp_apply, h0, htail]
  subst hL
  have hn : StableHomotopyGroup.mk (⟨n + 1, m + 2, h, L⟩ : E.Representative k) =
        StableHomotopyGroup.mk ⟨n, m + 1, h', x⟩ ∨
      StableHomotopyGroup.mk (⟨n + 1, m + 2, h, L⟩ : E.Representative k) =
        -StableHomotopyGroup.mk ⟨n, m + 1, h', x⟩ := by
    rcases hLs with rfl | rfl
    · exact .inl hs
    · exact .inr ((mk_flipLoop h _).trans (congrArg Neg.neg hs))
  rcases homotopic_permLoop (X := E.space (n + 1)) (x := E.base (n + 1)) (0 : Fin (m + 2)) π with H | H
  · rw [show StableHomotopyGroup.mk (⟨n + 1, m + 2, h, permLoop π L⟩ : E.Representative k) =
      StableHomotopyGroup.mk ⟨n + 1, m + 2, h, L⟩ from Quot.sound (Step.homotopic h (H L))]
    exact hn
  · rw [show StableHomotopyGroup.mk (⟨n + 1, m + 2, h, permLoop π L⟩ : E.Representative k) =
      -StableHomotopyGroup.mk ⟨n + 1, m + 2, h, L⟩ from
        (Quot.sound (Step.homotopic h (H L))).trans (mk_flipLoop h L)]
    rcases hn with e | e
    · exact .inr (congrArg Neg.neg e)
    · exact .inl ((congrArg Neg.neg e).trans (neg_neg _))

/-- Reading classes of a shift in the spectrum respects the sum. -/
theorem ofShift_add {j : ℕ} {k : ℤ} (a b : (E.shift j).StableHomotopyGroup k) :
    E.ofShift j k (a + b) = E.ofShift j k a + E.ofShift j k b := by
  obtain ⟨-, n, m, h, f, g, rfl, rfl, -⟩ := exists_concatenation a b
  rw [mk_add_mk]
  exact (mk_add_mk (E := E) (by push_cast at h ⊢; omega) f g).symm

/-- The loop at the end is a stable equivalence: on stable homotopy it is the point, up to sign. -/
theorem adjointPathsEnd_mem (E : Spectrum) : stableEquivalences E.adjointPathsEnd := by
  intro k
  have hk : k = k + 1 - ((1 : ℕ) : ℤ) := by push_cast; ring
  let val : E.adjointPaths.StableHomotopyGroup k →+ E.StableHomotopyGroup (k + 1 - ((1 : ℕ) : ℤ)) :=
    AddMonoidHom.mk' (fun c => E.ofShift 1 (k + 1)
      ((E.shift 1).loopHomotopyEquiv k (stableHomotopyMap E.adjointPathsEnd k c)))
      fun a b => by rw [stableHomotopyMap_add, loopHomotopyEquiv_add, ofShift_add]
  let pt : E.adjointPaths.StableHomotopyGroup k →+ E.StableHomotopyGroup k :=
    AddMonoidHom.mk' (stableHomotopyMap E.adjointPathsPoint k) (stableHomotopyMap_add _)
  let tr : E.StableHomotopyGroup k →+ E.StableHomotopyGroup (k + 1 - ((1 : ℕ) : ℤ)) :=
    AddMonoidHom.mk' (cast (congrArg E.StableHomotopyGroup hk)) (by
      have : ∀ {k' : ℤ} (e : k = k') (a b : E.StableHomotopyGroup k),
          cast (congrArg E.StableHomotopyGroup e) (a + b) =
            cast (congrArg E.StableHomotopyGroup e) a + cast (congrArg E.StableHomotopyGroup e) b := by
        rintro k' rfl a b; rfl
      exact this hk)
  have key : ∀ c, val c = tr (pt c) ∨ val c = -tr (pt c) := by
    intro c
    obtain ⟨N₀, hN⟩ := exists_rep_at c
    obtain ⟨n, m, h, g, rfl⟩ : ∃ (n m : ℕ) (h : ((m + 1 : ℕ) : ℤ) = n + k)
        (g : Ω^ (Fin (m + 1)) (E.adjointPaths.space n) (E.adjointPaths.base n)),
        StableHomotopyGroup.mk ⟨n, m + 1, h, g⟩ = c := by
      have h : ((((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat + 1 : ℕ) =
          ((N₀ + (1 - k).toNat : ℕ) : ℤ) + k := by omega
      obtain ⟨f, hf⟩ := hN _ _ h (Nat.le_add_right _ _)
      exact ⟨_, _, h, f, hf⟩
    have hK : ((m + 2 : ℕ) : ℤ) = (1 + n : ℕ) + (k + 1 - ((1 : ℕ) : ℤ)) := by
      push_cast at h ⊢; omega
    let g' : C(Fin (m + 1) → I, E.AdjointPathSpace n) := g.1
    let x := mapLoop E.adjointPathsPoint g
    let B : Ω^ (Fin (m + 2)) (E.space (n + 1)) (E.base (n + 1)) :=
      ⟨⟨fun y => E.structureMap n (flipTime n (y (Fin.last (m + 1))), x (Fin.init y)),
        (map_continuous (E.structureMap n)).comp (((continuous_flipTime n).comp
          (f := fun y : Fin (m + 2) → I => y (Fin.last (m + 1))) (continuous_apply _)).prodMk
          (x.1.continuous.comp (f := fun y : Fin (m + 2) → I => Fin.init y)
            (continuous_pi fun i => continuous_apply i.castSucc)))⟩,
        fun y hy => by
          obtain ⟨i, hi⟩ := hy
          rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
          · exact E.structureMap_collapse n _ _ (.inr (.inr (x.2 _ ⟨l, hi⟩)))
          · exact E.structureMap_collapse n _ _ ((flipTime_ends n hi).imp_right .inl)⟩
    have hB : val (.mk ⟨n, m + 1, h, g⟩) =
        .mk (⟨n + 1, m + 2, by push_cast at h ⊢; omega, B⟩ : E.Representative _) := by
      refine Eq.trans ?_ (mk_levelCast (Nat.add_comm n 1) _ hK B)
      refine Quot.sound (Step.homotopic hK (GenLoop.Homotopic.symm ⟨⟨⟨⟨fun p =>
        (g' (Fin.init p.2)).1.2 (p.1, p.2 (Fin.last (m + 1))), ?_⟩, fun y => ?_, fun y => ?_⟩,
        fun t y hy => ?_⟩⟩))
      · exact Continuous.eval
          (f := fun p : I × (Fin (m + 2) → I) => (g' (Fin.init p.2)).1.2)
          (g := fun p => (p.1, p.2 (Fin.last (m + 1))))
          ((continuous_snd.comp continuous_subtype_val).comp ((map_continuous g').comp
            ((show Continuous fun y : Fin (m + 2) → I => Fin.init y from
              continuous_pi fun i => continuous_apply i.castSucc).comp continuous_snd)))
          (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))
      · exact (g' (Fin.init y)).2.1 _
      · rfl
      · refine Eq.trans ?_ ((show Ω^ (Fin (m + 2)) (E.space (1 + n)) (E.base (1 + n)) from
          ⟨(E.levelCast (Nat.add_comm n 1)).comp B.1, fun y hy =>
            (congrArg (E.levelCast _) (B.2 y hy)).trans (E.levelCast_base _)⟩).2 y hy).symm
        obtain ⟨i, hi⟩ := hy
        rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
        · show (g' (Fin.init y)).1.2 _ = _
          rw [show g' (Fin.init y) = E.adjointPaths.base n from g.2 _ ⟨l, hi⟩]
          rfl
        · rcases hi with hi | hi
          · show (g' (Fin.init y)).1.2 (t, y (Fin.last (m + 1))) = _
            rw [hi]; exact ((g' (Fin.init y)).2.2 t).1
          · show (g' (Fin.init y)).1.2 (t, y (Fin.last (m + 1))) = _
            rw [hi]; exact ((g' (Fin.init y)).2.2 t).2
    have ht : tr (pt (.mk ⟨n, m + 1, h, g⟩)) =
        .mk (⟨n, m + 1, by push_cast at h ⊢; omega, x⟩ : E.Representative _) := by
      have : ∀ {k' : ℤ} (e : k = k') (h' : ((m + 1 : ℕ) : ℤ) = n + k'),
          cast (congrArg E.StableHomotopyGroup e) (.mk ⟨n, m + 1, h, x⟩) =
            StableHomotopyGroup.mk (⟨n, m + 1, h', x⟩ : E.Representative k') := by
        rintro k' rfl h'; rfl
      exact this hk _
    rw [hB, ht]
    exact mk_rotated_eq_or_neg _ _ x B fun _ => rfl
  have hbp : Function.Bijective pt := E.adjointPathsPoint_mem k
  have hb : Function.Bijective val := by
    refine ⟨(injective_iff_map_eq_zero val).2 fun c hc => ?_, fun d => ?_⟩
    · apply hbp.1
      rw [map_zero]
      refine (cast_bijective (congrArg E.StableHomotopyGroup hk)).1 ?_
      show tr (pt c) = tr 0
      rw [map_zero]
      rcases key c with e | e
      · exact e.symm.trans hc
      · exact neg_eq_zero.1 (e.symm.trans hc)
    · obtain ⟨d', hd'⟩ := (cast_bijective (congrArg E.StableHomotopyGroup hk)).2 d
      obtain ⟨c, rfl⟩ := hbp.2 d'
      obtain rfl : tr (pt c) = d := hd'
      rcases key c with e | e
      · exact ⟨c, e⟩
      · exact ⟨-c, by rw [map_neg, e, neg_neg]⟩
  exact ((((E.shift 1).loopHomotopyEquiv k).trans
    (E.shiftHomotopyEquiv 1 (k + 1))).bijective.of_comp_iff' _).1 hb

/-- Multiplication by `m` on loops multiplies stable homotopy by `m`. -/
theorem stableHomotopyMap_loopMultiple (m : ℕ) {k : ℤ} (c : E.loop.StableHomotopyGroup k) :
    stableHomotopyMap (E.loopMultiple m) k c = m • c := by
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  have h₀ : ((((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat + 1 : ℕ) =
      ((N₀ + (1 - k).toNat : ℕ) : ℤ) + k := by omega
  obtain ⟨f, rfl⟩ := hN _ _ h₀ (Nat.le_add_right _ _)
  generalize (((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat = d at h₀ f ⊢
  generalize N₀ + (1 - k).toNat = n at h₀ f ⊢
  have h : ((d + 2 : ℕ) : ℤ) = n + (k + 1) := by push_cast at h₀ ⊢; omega
  let Φ := AddMonoidHom.mk' (E.loopHomotopyEquiv k) loopHomotopyEquiv_add
  apply (E.loopHomotopyEquiv k).injective
  refine Eq.trans ?_ (map_nsmul Φ m _).symm
  show StableHomotopyGroup.mk (⟨n, d + 2, h, E.deloop (mapLoop (E.loopMultiple m) f)⟩ :
      E.Representative (k + 1)) = m • StableHomotopyGroup.mk ⟨n, d + 2, h, E.deloop f⟩
  induction m with
  | zero =>
    rw [zero_smul]
    exact (congrArg (fun g => StableHomotopyGroup.mk (⟨n, d + 2, h, g⟩ : E.Representative (k + 1)))
      (GenLoop.ext _ GenLoop.const fun y => rfl)).trans (stageClass_one h)
  | succ m ih =>
    let q : HomotopyGroup.Pi (d + 2) (E.space n) (E.base n) := Quotient.mk _ (E.deloop f)
    let p : HomotopyGroup.Pi (d + 2) (E.space n) (E.base n) :=
      Quotient.mk _ (E.deloop (mapLoop (E.loopMultiple m) f))
    refine Eq.trans (b := stageClass h (q * p)) ?_ ((stageClass_mul h q p).trans
      ((congrArg (stageClass h q + ·) ih).trans (succ_nsmul' _ m).symm))
    refine (congrArg (stageClass h) (Quotient.sound (homotopic_of_eq
      (g := GenLoop.transAt (Fin.last (d + 1)) (E.deloop (mapLoop (E.loopMultiple m) f))
        (E.deloop f)) (GenLoop.ext _ _ fun y => ?_)))).trans
      (congrArg (stageClass h) HomotopyGroup.mul_spec.symm)
    show ((iterateLoop m (asPath (f (Fin.init y)))).trans (asPath (f (Fin.init y))))
      (y (Fin.last (d + 1))) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy, Path.trans_apply]
    have hi : ∀ v, Fin.init (Function.update y (Fin.last (d + 1)) v) = Fin.init y :=
      fun v => Fin.init_update_last _ _
    split_ifs <;>
    · show _ = asPath _ _
      rw [hi, Function.update_self, Set.projIcc_of_mem]
      all_goals rfl

end Spectrum

open CategoryTheory

/-- Forgetting the action after twisting is isomorphic to the identity of the stable homotopy
category. -/
theorem nonempty_underlyingTwist_iso :
    Nonempty ((Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))) ≅
        𝟭 stableEquivalences.Localization) := by
  let a : ∀ E : Spectrum, stableEquivalences.Q.obj (gammaTwistFunctor.obj E).V ≅
      stableEquivalences.Q.obj E := fun E =>
    (Localization.Construction.wIso E.adjointPathsEnd E.adjointPathsEnd_mem).symm ≪≫
      Localization.Construction.wIso E.adjointPathsPoint E.adjointPathsPoint_mem
  let G := Localization.Construction.lift
    (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
    (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))
  let τ : G ⟶ 𝟭 _ := Localization.Construction.natTransExtension
    { app := fun E => (a E).hom
      naturality := fun E F φ => by
        rw [show (stableEquivalences.Q ⋙ G).map φ =
          stableEquivalences.Q.map (gammaTwistFunctor.map φ).hom from Category.id_comp _]
        change _ ≫ (a F).hom = (a E).hom ≫ stableEquivalences.Q.map φ
        let iE := Localization.Construction.wIso E.adjointPathsEnd E.adjointPathsEnd_mem
        let iF := Localization.Construction.wIso F.adjointPathsEnd F.adjointPathsEnd_mem
        have e₁ : stableEquivalences.Q.map (Spectrum.adjointPathsMap φ) ≫ iF.hom =
            iE.hom ≫ stableEquivalences.Q.map (gammaTwistFunctor.map φ).hom :=
          (Functor.map_comp _ _ _).symm.trans ((congrArg stableEquivalences.Q.map
            (show Spectrum.adjointPathsMap φ ≫ F.adjointPathsEnd =
              E.adjointPathsEnd ≫ (gammaTwistFunctor.map φ).hom from rfl)).trans
                (Functor.map_comp _ _ _))
        have e₂ : stableEquivalences.Q.map (Spectrum.adjointPathsMap φ) ≫
            stableEquivalences.Q.map F.adjointPathsPoint =
            stableEquivalences.Q.map E.adjointPathsPoint ≫ stableEquivalences.Q.map φ :=
          (Functor.map_comp _ _ _).symm.trans ((congrArg stableEquivalences.Q.map
            (show Spectrum.adjointPathsMap φ ≫ F.adjointPathsPoint =
              E.adjointPathsPoint ≫ φ from rfl)).trans (Functor.map_comp _ _ _))
        show _ ≫ iF.inv ≫ stableEquivalences.Q.map F.adjointPathsPoint =
          (iE.inv ≫ stableEquivalences.Q.map E.adjointPathsPoint) ≫ stableEquivalences.Q.map φ
        have key : ∀ {A B A' B' C D : stableEquivalences.Localization} (i : A ≅ A') (j : B ≅ B')
            (p : A ⟶ B) (f : A' ⟶ B') (x : A ⟶ C) (y : B ⟶ D) (g : C ⟶ D),
            p ≫ j.hom = i.hom ≫ f → p ≫ y = x ≫ g → f ≫ j.inv ≫ y = (i.inv ≫ x) ≫ g :=
          fun i j p f x y g h₁ h₂ => by
            rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← Category.assoc, ← h₁, Category.assoc,
              j.hom_inv_id_assoc]
        exact key iE iF _ _ _ _ _ e₁ e₂ }
  have happ : ∀ X, IsIso (τ.app X) := fun X => by
    have e : τ.app X = (a X.as.obj).hom :=
      congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X.as.obj
    rw [e]
    exact Iso.isIso_hom _
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

/-- Twisting is faithful on the stable homotopy category. -/
theorem gammaTwist_map_injective {E F : Spectrum} :
    Function.Injective fun u : HomotopyClasses E F => (Localization.Construction.lift
      (gammaTwistFunctor ⋙ (borelEquivalences TwoGroup).Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))).map u := by
  intro u v h
  let U : BorelHomotopyCategory TwoGroup ⥤ stableEquivalences.Localization :=
    Localization.Construction.lift (W := borelEquivalences TwoGroup)
      (Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ φ h => MorphismProperty.Q_inverts _ φ.hom h)
  obtain ⟨i⟩ := nonempty_underlyingTwist_iso
  have huniq : Localization.Construction.lift (gammaTwistFunctor ⋙ (borelEquivalences TwoGroup).Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h)) ⋙ U = _ :=
    Localization.Construction.uniq _ (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))) rfl
  exact (eqToIso huniq ≪≫ i).hom.naturality u |>.symm.trans
    ((congrArg (· ≫ _) (congrArg U.map h)).trans ((eqToIso huniq ≪≫ i).hom.naturality v)) |> fun e =>
      (cancel_epi _).1 e

/-- A trivial class induces zero. -/
theorem inducedMap_trivial {A B : Spectrum} (k : ℤ) (c : A.StableHomotopyGroup k) :
    Spectrum.inducedMap (stableEquivalences.Q.map (Spectrum.trivialMap A B)) k c = 0 := by
  rw [inducedMap_Q]
  obtain ⟨⟨n, m, h, f⟩⟩ := c
  exact (Spectrum.mk_eq_const ⟨0, GenLoop.Homotopic.refl _⟩ (n := n) (m := m) h).trans
    (Spectrum.mk_const_eq h _)

/-- A class killed by multiplication by `m` takes stable homotopy to classes killed by `m`. -/
theorem nsmul_inducedMap_of_killed (m : ℕ) {B T : Spectrum} (u : HomotopyClasses B T)
    (h : (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))).map u ≫ stableEquivalences.Q.map ((T.shift 1).loopMultiple m) =
      stableEquivalences.Q.map (Spectrum.trivialMap (B.shift 1).loop (T.shift 1).loop))
    (k : ℤ) (c : B.StableHomotopyGroup k) : m • Spectrum.inducedMap u k c = 0 := by
  obtain ⟨i⟩ := nonempty_underlyingTwist_iso
  let iB : stableEquivalences.Q.obj (B.shift 1).loop ≅ stableEquivalences.Q.obj B :=
    i.app (stableEquivalences.Q.obj B)
  let iT : stableEquivalences.Q.obj (T.shift 1).loop ≅ stableEquivalences.Q.obj T :=
    i.app (stableEquivalences.Q.obj T)
  let w : HomotopyClasses (B.shift 1).loop (T.shift 1).loop := (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))).map u
  let d : (B.shift 1).loop.StableHomotopyGroup k := Spectrum.inducedMap iB.inv k c
  have hd : Spectrum.inducedMap iT.hom k (Spectrum.inducedMap w k d) = Spectrum.inducedMap u k c := by
    refine (inducedMap_comp w iT.hom k d).symm.trans ((inducedMap_comp iB.inv _ k c).symm.trans ?_)
    refine congrArg (fun z => Spectrum.inducedMap (E := B) (F := T) z k c) ?_
    exact (congrArg (iB.inv ≫ ·) (i.hom.naturality u)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) iB.inv_hom_id).trans (Category.id_comp _)))
  have hw : m • Spectrum.inducedMap w k d = 0 := by
    refine (Spectrum.stableHomotopyMap_loopMultiple m _).symm.trans ?_
    refine (inducedMap_Q _ k _).symm.trans ((inducedMap_comp w _ k d).symm.trans ?_)
    exact (congrArg (fun z => Spectrum.inducedMap (E := (B.shift 1).loop) (F := (T.shift 1).loop)
      z k d) h).trans (inducedMap_trivial k d)
  rw [← hd]
  exact ((inducedHom iT.hom k).map_nsmul m _).symm.trans
    ((congrArg (inducedHom iT.hom k) hw).trans (map_zero _))

end StableHomotopy

end Canon

end
