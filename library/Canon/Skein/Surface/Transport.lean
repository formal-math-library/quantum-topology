import Canon.Skein.Surface.SimpleDiagram


noncomputable section

open Set

local notation "𝕀" => Ioo (-1 : ℝ) 1

def FramedLink.map {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N)
    (L : FramedLink M) : FramedLink N :=
  ⟨L.ι, fun k => (e : C(M, N)).comp (L.toFun k), fun _ _ h => L.injective (e.injective h)⟩

def SurfaceFramedLink.transport {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']
    (φ : F ≃ₜ F') (L : FramedLink (F × 𝕀)) : FramedLink (F' × 𝕀) :=
  L.map (φ.prodCongr (Homeomorph.refl 𝕀))
