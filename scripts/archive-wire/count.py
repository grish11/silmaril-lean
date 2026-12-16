import hashlib
from pathlib import Path
import subprocess
import tempfile
import zipfile


def check(path, count):
    with zipfile.ZipFile(path, "w", allowZip64=count > 65535) as archive:
        for index in range(count):
            archive.writestr(zipfile.ZipInfo(str(index)), b"")
    with zipfile.ZipFile(path) as archive:
        assert len(archive.infolist()) == count and archive.testzip() is None
    raw = path.read_bytes()
    assert raw[-22:-10] == bytes.fromhex("504b050600000000ffffffff")
    print(len(raw), hashlib.sha256(raw).hexdigest(), flush=True)
    driver = Path(__file__).with_name("Count.lean")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", driver, path, str(count)], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for count in (65535, 65536):
            check(Path(tmp) / "count.zip", count)
