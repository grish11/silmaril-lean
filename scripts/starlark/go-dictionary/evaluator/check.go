// Run from the pinned starlark-go checkout with the Lean fixture JSON on stdin.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

type fixture struct {
	Name   string
	Source string
	Oracle string
}

func observe(fixture fixture) string {
	globals, err := starlark.ExecFileOptions(&syntax.FileOptions{}, &starlark.Thread{}, "checked-dict.star", fixture.Source, nil)
	if err != nil {
		switch {
		case strings.Contains(err.Error(), `key "missing" not in dict`):
			return "missing key"
		case strings.Contains(err.Error(), "unhashable type: list"):
			return "unhashable list"
		default:
			return err.Error()
		}
	}
	value, ok := globals["out"]
	if !ok {
		return "missing output"
	}
	return value.String()
}

func main() {
	var fixtures []fixture
	if err := json.NewDecoder(os.Stdin).Decode(&fixtures); err != nil {
		panic(err)
	}
	if len(fixtures) == 0 {
		panic("no fixtures")
	}
	for _, fixture := range fixtures {
		got := observe(fixture)
		if got != fixture.Oracle {
			panic(fmt.Sprintf("%s: got %q, want %q", fixture.Name, got, fixture.Oracle))
		}
		fmt.Printf("PASS %s: %s\n", fixture.Name, got)
	}
}
