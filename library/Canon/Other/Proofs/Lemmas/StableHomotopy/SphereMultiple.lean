import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSpectrum
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeLoopDegree
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup
import Canon.Other.Proofs.StableHomotopy.LoopSuspension

/-!
# Multiples of the identity class of the sphere spectrum

In the loops of the suspended sphere spectrum no positive multiple of the class of the identities
of the spheres is the class of the constant loops.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy
open LinkHomology

/-- A point of the cube and a further coordinate, put last. -/
def lastCoordinate {N : ℕ} (y : Fin N → I) (s : I) : Fin (1 + N) → I :=
  fun i => if h : (i : ℕ) < N then y ⟨i, h⟩ else s

theorem continuous_lastCoordinate (N : ℕ) :
    Continuous fun z : (Fin N → I) × I => lastCoordinate z.1 z.2 :=
  continuous_pi fun i => by
    simp only [lastCoordinate]
    split_ifs with h
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_snd

/-- The identity of the sphere of dimension `1 + N` along the last coordinate. -/
def adjointPath (N : ℕ) (y : Fin N → I) :
    Path ((sphereSpectrum.shift 1).base N) ((sphereSpectrum.shift 1).base N) where
  toFun s := SphereWedge.mk () (lastCoordinate y s)
  continuous_toFun := (SphereWedge.continuous_mk _).comp
    ((continuous_lastCoordinate N).comp (continuous_const.prodMk continuous_id))
  source' := SphereWedge.mk_eq_base ⟨⟨N, show N < 1 + N by omega⟩, Or.inl (dif_neg (lt_irrefl N))⟩
  target' := SphereWedge.mk_eq_base ⟨⟨N, show N < 1 + N by omega⟩, Or.inr (dif_neg (lt_irrefl N))⟩

/-- The identity of the sphere of dimension `1 + N`, read as an `N`-loop of paths. -/
def adjointIdentityLoop (N : ℕ) :
    Ω^ (Fin N) ((sphereSpectrum.shift 1).loop.space N) ((sphereSpectrum.shift 1).loop.base N) :=
  ⟨⟨adjointPath N, Path.continuous_uncurry_iff.1
      ((SphereWedge.continuous_mk _).comp (continuous_lastCoordinate N))⟩,
    fun _ ⟨i, hi⟩ => Path.ext (funext fun _ => SphereWedge.mk_eq_base
      ⟨⟨i, by omega⟩, hi.imp (fun h => (dif_pos i.2).trans h) fun h => (dif_pos i.2).trans h⟩)⟩

theorem suspendLoop_adjointIdentityLoop (N : ℕ) :
    (sphereSpectrum.shift 1).loop.suspendLoop (adjointIdentityLoop N) =
      adjointIdentityLoop (N + 1) := by
  refine GenLoop.ext _ _ fun y => Path.ext (funext fun s => ?_)
  show SphereWedge.mk () (Fin.cons (y 0) (lastCoordinate (Fin.tail y) s)) =
    SphereWedge.mk () (lastCoordinate y s)
  refine congrArg (SphereWedge.mk ()) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.cons_zero, lastCoordinate, dif_pos (show ((0 : Fin (1 + N + 1)) : ℕ) < N + 1 by simp)]
    rfl
  · simp only [Fin.cons_succ, lastCoordinate, Fin.val_succ]
    by_cases h : (i : ℕ) < N
    · rw [dif_pos h, dif_pos (show (i : ℕ) + 1 < N + 1 by omega)]
      rfl
    · rw [dif_neg h, dif_neg (show ¬ (i : ℕ) + 1 < N + 1 by omega)]

/-- Iterated concatenation of the adjoint of the identity is the multiple of the identity loop. -/
theorem iterateLoop_adjointIdentityLoop (N : ℕ) : ∀ (m : ℕ) (q : Fin (1 + N) → I),
    Spectrum.iterateLoop (E := sphereSpectrum.shift 1) m
        (adjointPath N fun i => q ⟨i, by omega⟩) (q ⟨N, by omega⟩) =
      CubeLoop.multipleLoop ⟨N, by omega⟩ m q
  | 0, _ => rfl
  | m + 1, q => by
    show ((Spectrum.iterateLoop m (adjointPath N fun i => q ⟨i, by omega⟩) : Path _ _).trans
      (adjointPath N fun i => q ⟨i, by omega⟩)) _ = GenLoop.transAt _ _ _ q
    refine (Path.trans_apply _ _ _).trans ?_
    have e : ∀ v, (fun i : Fin N => Function.update q (⟨N, by omega⟩ : Fin (1 + N)) v ⟨i, by omega⟩) =
        fun i : Fin N => q ⟨i, by omega⟩ := fun v => funext fun i =>
      Function.update_of_ne (fun h => (ne_of_lt i.2) (congrArg Fin.val h)) v q
    split_ifs with h
    · refine Eq.trans ?_ ((iterateLoop_adjointIdentityLoop N m _).trans
        (CubeLoop.transAt_apply_lower _ _ _ h).symm)
      rw [e, Function.update_self]
      exact congrArg _ (Set.projIcc_of_mem _ _).symm
    · refine Eq.trans ?_ (CubeLoop.transAt_apply_upper _ _ _ (not_le.1 h).le).symm
      refine congrArg (SphereWedge.mk ()) (funext fun i => ?_)
      by_cases hi : (i : ℕ) < N
      · exact (dif_pos hi).trans (Function.update_of_ne
          (fun h' => (ne_of_lt hi) (congrArg Fin.val h')) _ q).symm
      · rw [show i = ⟨N, Nat.lt_add_of_pos_left Nat.one_pos⟩ from Fin.ext (show (i : ℕ) = N by omega)]
        exact ((dif_neg (lt_irrefl N)).trans (Set.projIcc_of_mem _ _).symm).trans
          (Function.update_self _ _ q).symm

/-- No positive multiple of the class of the identities is the class of the constant loops. -/
theorem loopMultiple_identityClass_ne {m : ℕ} (hm : m ≠ 0) :
    Spectrum.stableHomotopyMap ((sphereSpectrum.shift 1).loopMultiple m) 0
        (.mk ⟨0, 0, rfl, adjointIdentityLoop 0⟩) ≠ .mk ⟨0, 0, rfl, GenLoop.const⟩ := by
  intro h
  let φ := (sphereSpectrum.shift 1).loopMultiple m
  let b : ℕ → (sphereSpectrum.shift 1).loop.Representative 0 := fun N =>
    ⟨N, N, by simp, Spectrum.mapLoop φ (adjointIdentityLoop N)⟩
  have hs : ∀ N, (b N).suspend = b (N + 1) := fun N => by
    refine congrArg (fun g => (⟨N + 1, N + 1, by simp, g⟩ :
      (sphereSpectrum.shift 1).loop.Representative 0)) ?_
    rw [← suspendLoop_adjointIdentityLoop]
    exact GenLoop.ext _ _ fun y => (φ.comm _ _ _).symm
  have hi : ∀ j, (b 0).suspendIter j = b j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact (congrArg Spectrum.Representative.suspend ih).trans (hs j)
  have hc : Spectrum.IsEventuallyNull
      (⟨0, 0, rfl, GenLoop.const⟩ : (sphereSpectrum.shift 1).loop.Representative 0) :=
    ⟨0, .refl _⟩
  obtain ⟨j, hj⟩ := (congrArg Spectrum.isNullClass h).mpr hc
  change GenLoop.Homotopic ((b 0).suspendIter j).loop GenLoop.const at hj
  rw [hi] at hj
  obtain ⟨H⟩ := hj
  let front : C(Fin (1 + j) → I, Fin j → I) :=
    ⟨fun q i => q ⟨i, by omega⟩, continuous_pi fun i => continuous_apply _⟩
  let path : C(I × (Fin (1 + j) → I), Path ((sphereSpectrum.shift 1).base j)
      ((sphereSpectrum.shift 1).base j)) :=
    ⟨fun z => H (z.1, front z.2), (map_continuous H).comp
      (continuous_fst.prodMk (front.continuous.comp continuous_snd))⟩
  have h0 : ∀ q, H (0, front q) = Spectrum.iterateLoop m (adjointPath j (front q)) :=
    fun q => H.apply_zero _
  refine CubeLoop.not_homotopic_multipleLoop (⟨j, by omega⟩ : Fin (1 + j)) hm
    ⟨⟨⟨⟨fun z => path z (z.2 ⟨j, by omega⟩),
      (path.continuous).eval ((continuous_apply _).comp continuous_snd)⟩, fun q => ?_, fun q => ?_⟩,
      fun t q hq => ?_⟩⟩
  · show path (0, q) (q ⟨j, _⟩) = _
    exact (congrArg (fun p : Path ((sphereSpectrum.shift 1).base j) _ => p (q ⟨j, by omega⟩))
      (h0 q)).trans (iterateLoop_adjointIdentityLoop j m q)
  · exact congrArg (fun p : Path ((sphereSpectrum.shift 1).base j) _ => p (q ⟨j, by omega⟩))
      (H.apply_one _)
  · show path (t, q) (q ⟨j, _⟩) = CubeLoop.multipleLoop _ m q
    rw [← iterateLoop_adjointIdentityLoop j m q]
    obtain ⟨i, hi⟩ := hq
    by_cases hij : (i : ℕ) < j
    · exact congrArg (fun p : Path ((sphereSpectrum.shift 1).base j) _ => p (q ⟨j, by omega⟩))
        (H.eq_fst t ⟨⟨i, hij⟩, hi⟩)
    · rw [show i = ⟨j, by omega⟩ from Fin.ext (by have := i.2; simp only; omega)] at hi
      rcases hi with hi | hi <;> rw [hi] <;>
        first
          | exact (path (t, q)).source.trans (Path.source _).symm
          | exact (path (t, q)).target.trans (Path.target _).symm

/-- Twice the class of the identities of the spheres is not zero. -/
theorem sphereClass_add_self_ne_zero :
    Spectrum.StableHomotopyGroup.mk (sphereRepresentative 1) +
      Spectrum.StableHomotopyGroup.mk (sphereRepresentative 1) ≠ 0 := by
  intro h
  rw [sphereRepresentative, Spectrum.mk_add_mk] at h
  let g : ∀ j : ℕ, Ω^ (Fin (j + 1)) (sphereSpectrum.space (j + 1)) (sphereSpectrum.base (j + 1)) :=
    fun j => GenLoop.transAt (Fin.last j) (CubeLoop.identityLoop (j + 1))
      (CubeLoop.identityLoop (j + 1))
  let r : ℕ → sphereSpectrum.Representative 0 := fun j => ⟨j + 1, j + 1, by simp, g j⟩
  have hi : ∀ j, (r 0).suspendIter j = r j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine (congrArg Spectrum.Representative.suspend ih).trans ?_
      refine congrArg (fun l => (⟨j + 1 + 1, j + 1 + 1, by simp, l⟩ :
        sphereSpectrum.Representative 0)) ((Spectrum.suspendLoop_transAt (Fin.last j) _ _).trans ?_)
      have e : sphereSpectrum.suspendLoop (CubeLoop.identityLoop (j + 1)) =
          CubeLoop.identityLoop (j + 1 + 1) := GenLoop.ext _ _ fun y =>
        congrArg (SphereWedge.mk (X := Unit) ()) (Fin.cons_self_tail y)
      rw [e]
      rfl
  obtain ⟨j, hj⟩ := (congrArg Spectrum.isNullClass h).mpr ⟨0, .refl _⟩
  have hj' : GenLoop.Homotopic (g j) GenLoop.const := by
    have e := hi j
    revert hj
    change GenLoop.Homotopic ((r 0).suspendIter j).loop GenLoop.const → _
    rw [e]
    exact id
  have hn := ((CubeLoop.isNullAway_loopChain_transAt (Fin.last j)
    (CubeLoop.identityLoop (j + 1)) (CubeLoop.identityLoop (j + 1))).add
      (CubeLoop.isNullAway_loopChain_sub (f := GenLoop.transAt (Fin.last j)
        (CubeLoop.identityLoop (j + 1)) (CubeLoop.identityLoop (j + 1))) hj')).sub
          CubeLoop.isNullAway_loopChain_const
  have e : ∀ a b c : singularChains (SphereWedge (j + 1) Unit) (j + 1),
      a - (b + b) + (c - a) - c = (-2 : ℤ) • b := fun a b c => by
    rw [neg_zsmul, two_zsmul]
    abel
  have hn' : IsNullAway {CubeLoop.centre (j + 1)}
      ((-2 : ℤ) • CubeLoop.loopChain (CubeLoop.identityLoop (j + 1))) := Eq.subst (e _ _ _) hn
  exact absurd (CubeLoop.eq_zero_of_isNullAway hn') (by norm_num)

end StableHomotopy

end Canon

end
