import Target
import ChainWidth
import ChainCrossing

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n w h P hgrid huni
  obtain ⟨p,hp,hm⟩ := huni (GridDimensions.chainGraph n) (GridDimensions.planar_chain n)
  choose x y hxy using fun i => (hgrid (p i)).mp (hm i)
  exact ⟨GridDimensions.grid_axis_bound hp x 0 (fun i => (hxy i).1.symm),
    GridDimensions.grid_axis_bound hp y 1 (fun i => (hxy i).2.symm)⟩
