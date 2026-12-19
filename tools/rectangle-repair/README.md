# Repair a rectangle cover

Find up to two additional empty rectangles that cover the remaining required cells in a Boolean matrix. A successful answer lists the rectangles. An impossible answer gives an odd cycle of required cells, which can be checked against the matrix without repeating the search.

Run from the Toolset repository root.

```sh
go build -o /tmp/rectangle-repair ./tools/rectangle-repair
/tmp/rectangle-repair problem.json > certificate.json
/tmp/rectangle-repair -verify certificate.json problem.json
```

The matrix uses `1` for a forbidden cell and `0` for a permitted cell. By default every permitted cell is required. Supply an optional `required` mask of the same dimensions to select a subset with `1` bits. The optional `fixed` rectangles represent selections already made. Their row and column indices start at zero. The tool checks every fixed rectangle against the matrix and removes the cells it covers from the demand.

```json
{
  "matrix": ["011", "101", "110"],
  "fixed": [{"rows": [0], "columns": [0]}]
}
```

The two remaining diagonal cells each need their own rectangle. Removing the fixed rectangle from this example gives a three-cell obstruction. A matrix or certificate filename of `-` reads that input from standard input. A valid cover or obstruction exits successfully. Invalid input and failed verification exit with an error.

Two required cells conflict when either crossed cell is forbidden. A set of cells fits in one empty rectangle exactly when it contains no conflicting pair. The solver tests whether the conflict graph is bipartite. For a bipartite graph the row and column projections of each color class give the repair. A same-color edge during breadth-first search gives a simple odd cycle. The solver tests conflicts directly against the input matrix, using quadratic time in the number of remaining cells and linear working space for the graph traversal.

This test also certifies failed partial covers in larger searches. On the 21×21 projective-plane table, every choice of four translation orbits leaves a three-cell obstruction to any two-rectangle completion. [Pinned search and replay](https://github.com/m66se/toolset/issues/315#issuecomment-7308628691)
