#![forbid(unsafe_code)]

use noble_os_port::StdHostIoPort;
use noble_verify_core::ports::{
    i32_to_decimal_string, join_path_list, path_ancestors, path_file_name, path_is_absolute,
    path_join, path_parent, path_starts_with, u64_to_decimal_string, HostCmdSpec, HostIoErrorKind,
    HostIoPort, JsonWriter,
};
use noble_verify_core::witness_envelope::mini_json::parse_strict_json;

#[test]
fn path_and_json_helpers_behave_like_posix_and_rfc8259() {
    assert!(path_is_absolute("/nix/store/x"));
    assert!(!path_is_absolute("rel/path"));
    assert_eq!(path_join("/a/b", "c"), "/a/b/c");
    assert_eq!(path_join("/a/b/", "c"), "/a/b/c");
    assert_eq!(path_join("/a/b", "/x"), "/x");
    assert_eq!(path_parent("/a/b/c"), Some("/a/b"));
    assert_eq!(path_parent("/a"), Some("/"));
    assert_eq!(path_parent("/"), None);
    assert_eq!(path_parent("a"), Some(""));
    assert_eq!(path_file_name("/a/b/c.txt"), Some("c.txt"));
    assert_eq!(path_file_name("/"), None);
    assert_eq!(path_file_name("."), None);
    assert_eq!(path_file_name(".."), None);
    assert!(path_starts_with("/tmp/a/b", "/tmp/a"));
    assert!(!path_starts_with("/tmp/ab", "/tmp/a"));
    assert!(path_starts_with("/tmp/a", "/tmp/a"));
    assert_eq!(path_ancestors("/a/b/c"), vec!["/a/b/c", "/a/b", "/a", "/"]);
    assert_eq!(join_path_list(&["/a", "/b"]), "/a:/b");
    assert_eq!(u64_to_decimal_string(0), "0");
    assert_eq!(u64_to_decimal_string(8_388_608), "8388608");
    assert_eq!(i32_to_decimal_string(-42), "-42");

    let mut jw = JsonWriter::new(true);
    jw.begin_obj();
    jw.field_str("name", "a\"b\\c\n");
    jw.field_u64("n", 42);
    jw.field_bool("ok", true);
    jw.field_static_str_slice("ax", &["propext", "Quot.sound"]);
    jw.end_obj();
    let s = jw.finish();
    let parsed = parse_strict_json(&s).expect("valid JSON");
    let obj = parsed.as_object().expect("object");
    assert_eq!(obj.get("name").unwrap().as_str().unwrap(), "a\"b\\c\n");
    assert_eq!(obj.get("n").unwrap().as_u64_strict().unwrap(), 42);
    assert!(obj.get("ok").unwrap().as_bool().unwrap());
}

#[test]
fn std_host_io_port_file_and_cmd_roundtrip() {
    let io = StdHostIoPort::new();
    let dir = format!(
        "/tmp/.noble-os-port-test-{}-{}",
        io.process_id(),
        io.next_temp_seq()
    );
    io.create_dir(&dir, false, Some(0o700)).expect("mkdir");
    let f = path_join(&dir, "a.txt");
    io.write_file(&f, b"hello", true, Some(0o600))
        .expect("write");
    assert_eq!(io.read_file(&f, Some(10)).expect("read"), b"hello");
    assert_eq!(
        io.read_file(&f, Some(3)).unwrap_err().kind,
        HostIoErrorKind::QuotaExceeded
    );
    let m = io.symlink_metadata(&f).expect("lstat");
    assert!(m.is_file && !m.is_symlink && m.len == 5);
    assert_eq!(io.read_dir_names(&dir).expect("readdir"), vec!["a.txt"]);

    let mut spec = HostCmdSpec::new("/bin/sh".to_string());
    spec.args = vec!["-c".to_string(), "printf hi".to_string()];
    let out = io.run_cmd(&spec).expect("run_cmd");
    assert!(out.success && out.stdout == b"hi");

    let outs = io.run_cmds_parallel(&[spec.clone(), spec]);
    assert_eq!(outs.len(), 2);
    assert!(outs[0].as_ref().unwrap().stdout == b"hi");
    assert!(outs[1].as_ref().unwrap().stdout == b"hi");

    io.remove_file(&f).expect("rm");
    io.remove_dir(&dir).expect("rmdir");
}
